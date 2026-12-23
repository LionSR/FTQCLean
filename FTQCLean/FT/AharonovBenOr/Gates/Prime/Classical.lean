/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Binary.Reflections
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.FieldGates
import FTQCLean.FT.AharonovBenOr.Density.Universal.LocalUniversality
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Classical and Fourier gates on two prime-field registers

Permutations of two registers obtained from the gates of Section 6.3 with a borrowed register, and
the phases of the Fourier gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

/-!
## Independent translations of rows and columns

Moving two distinct points to the same canonical ordered pair
proves double transitivity without a classification of finite
permutation groups.
-/

section

def horizontal (f : F → F) : Perm D :=
  Equiv.prodCongrLeft fun y => Equiv.addRight (f y)

def vertical (f : F → F) : Perm D :=
  Equiv.prodCongrRight fun x => Equiv.addRight (f x)

def exchange (p : ℕ) : Perm (ZMod p × ZMod p) := Equiv.prodComm _ _

structure Lines (H : Subgroup (Perm D)) : Prop where
  rows : ∀ f, horizontal f ∈ H
  swap : exchange p ∈ H

variable {H : Subgroup (Perm (ZMod p × ZMod p))}

theorem Lines.columns (h : Lines H) (f : F → F) : vertical f ∈ H :=
  H.mul_mem (H.mul_mem h.swap (h.rows f)) h.swap

theorem Lines.normalize_y (h : Lines H) (a b : D) (hab : a.2 ≠ b.2) :
    ∃ e ∈ H, e a = (0, 0) ∧ e b = (1, 1) := by
  let r : F → F := fun y => if y = a.2 then -a.1 else 1 - b.1
  let c : F → F := fun x => if x = 0 then -a.2 else 1 - b.2
  refine ⟨vertical c * horizontal r, H.mul_mem (h.columns c) (h.rows r), ?_, ?_⟩
  · change (a.1 + r a.2, a.2 + c (a.1 + r a.2)) = _
    simp [c, r]
  change (b.1 + r b.2, b.2 + c (b.1 + r b.2)) = _
  simp [c, r, hab.symm, add_sub_cancel]

theorem Lines.normalize (h : Lines H) {a b : D} (hab : a ≠ b) :
    ∃ e ∈ H, e a = (0, 0) ∧ e b = (1, 1) := by
  by_cases hy : a.2 ≠ b.2
  · exact h.normalize_y a b hy
  have hx : a.1 ≠ b.1 := fun e => hab (Prod.ext e (not_not.mp hy))
  obtain ⟨e, he, ea, eb⟩ := h.normalize_y (exchange p a) (exchange p b) hx
  exact ⟨e * exchange p, H.mul_mem he h.swap, ea, eb⟩

theorem Lines.primitive (h : Lines H) : MulAction.IsPreprimitive H D := by
  apply MulAction.isPreprimitive_of_is_two_pretransitive
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨e, he, ea, eb⟩ := h.normalize hab
  obtain ⟨f, hf, fc, fd⟩ := h.normalize hcd
  refine ⟨⟨f⁻¹ * e, H.mul_mem (H.inv_mem hf) he⟩, ?_, ?_⟩
  · exact f.symm_apply_eq.mpr (ea.trans fc.symm)
  exact f.symm_apply_eq.mpr (eb.trans fd.symm)

end

section

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

/-!
## A nonreal phase over every prime field of order above three

The same one-register gate is applied on every row. The inverse
uses the opposite coefficient from the list on page 1234.
-/

section

open TwoBlockSumBoundary.PolynomialFrame

def phase (c : F) : U₂ :=
  ⟨diagonal (fun x : D => QuditPauli.phaseChar p (c * x.2)),
    Matrix.mem_unitaryGroup_iff'.mpr (phase_gram (fun _ => FieldGate.phase_norm _))⟩

theorem phase_inverse (c : F) : (phase c)⁻¹ = phase (-c) := by
  apply Subtype.ext
  rw [coe_inv']
  change (diagonal (fun x : D => QuditPauli.phaseChar p (c * x.2)))ᴴ = diagonal _
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply, GenPauli.star_addChar, neg_mul]

def root (p : ℕ) [Fact p.Prime] := QuditPauli.phaseChar p 1

theorem root_nonreal (hp : 3 < p) : (root p).im ≠ 0 := by
  intro h
  have he : star (root p) = root p := by
    apply Complex.ext <;> simp [h]
  rw [root, GenPauli.star_addChar] at he
  have hu := QuditPauli.phaseChar_injective p he
  have ht : (↑(2 : ℕ) : F) = 0 := by
    rw [Nat.cast_ofNat, one_add_one_eq_two.symm, ← neg_eq_iff_add_eq_zero]
    exact hu
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
    ((ZMod.natCast_eq_zero_iff _ _).mp ht)

end

/-!
## The physical one-coordinate Fourier operation

Only the entries on its zero row enter the density proof.
The opposite unit coefficient implements its adjoint.
-/

def fourier (c : Fˣ) : U₂ :=
  ⟨(1 : Matrix F F ℂ) ⊗ₖ weightedFourier p c, Matrix.kronecker_mem_unitary
    (one_mem (Matrix.unitaryGroup F ℂ)) (weightedFourier_unitary _ _)⟩

theorem weighted_adjoint (c : Fˣ) :
    (weightedFourier p c)ᴴ = weightedFourier p (-c) := by
  ext x y
  rw [weightedFourier_adjoint_apply, weightedFourier_apply, Units.val_neg, neg_mul, mul_neg]

theorem fourier_inverse (c : Fˣ) : (fourier c)⁻¹ = fourier (-c) := by
  apply Subtype.ext
  rw [coe_inv']
  change ((1 : Matrix F F ℂ) ⊗ₖ weightedFourier p c)ᴴ =
    (1 : Matrix F F ℂ) ⊗ₖ weightedFourier p (-c)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, weighted_adjoint]

def amplitude (p : ℕ) : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹

theorem amplitude_square : (p : ℂ) * (amplitude p * amplitude p) = 1 := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := Real.mul_self_sqrt (Nat.cast_nonneg p)
  rw [amplitude, ← mul_inv, ← Complex.ofReal_mul, h, Complex.ofReal_natCast, mul_inv_cancel₀ hn]

theorem entry (a b x : F) :
    (fourier (1 : Fˣ)).val (a, 0) (b, x) = if a = b then amplitude p else 0 := by
  change ((1 : Matrix F F ℂ) ⊗ₖ weightedFourier p 1) _ _ = _
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, weightedFourier_apply, amplitude,
    AddChar.map_zero_eq_one]

theorem mixes : Mixes (fourier (1 : Fˣ)) := by
  have hn : amplitude p ≠ 0 := fun h => by
    have hv := amplitude_square (p := p)
    simp [h] at hv
  refine ⟨(0, 0), (0, 0), (0, 1), by simp, ?_, ?_⟩ <;> simp [entry, hn]

/-!
## The rational trace for a two-coordinate field Fourier gate

Exchanging states with distinct first coordinates and the same
zero second coordinate gives trace parameter 4/p minus 2.
-/

section

def traceNumerator (p : ℕ) : ℤ := 4 - 2 * (p : ℤ)

theorem residue (hp : 3 < p) : (traceNumerator p : F) ≠ 0 := by
  have ht : (↑(2 : ℕ) : F) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [traceNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, sub_zero]
  have he : ((4 : ℤ) : F) = (↑(2 : ℕ) : F) * ↑(2 : ℕ) := by norm_num
  rw [he]
  exact mul_ne_zero ht ht

local notation "A" => ((0, 0) : ZMod p × ZMod p)
local notation "B" => ((1, 0) : ZMod p × ZMod p)
local notation "U" => Subtype.val (fourier (1 : (ZMod p)ˣ))

theorem fourier_trace :
    (p : ℂ) * (gap A B (U *ᵥ direction A B) * gap A B (Uᴴ *ᵥ direction A B) - 2) =
      traceNumerator p := by
  have hc : star (amplitude p) = amplitude p := by simp [amplitude]
  simp only [gap_mul, Matrix.conjTranspose_apply, entry, zero_ne_one, one_ne_zero, ite_true,
    ite_false, hc, star_zero, traceNumerator]
  push_cast
  linear_combination 4 * amplitude_square (p := p)

theorem plane_large (hp : 3 < p) : 4 < Fintype.card D := by
  rw [Fintype.card_prod, ZMod.card]
  exact lt_of_lt_of_le (by decide : 4 < 4 * 4) (Nat.mul_le_mul hp hp)

end

end

/-!
## An odd field permutation with no extra register

Multiplying by a generator cycles all nonzero elements and fixes
zero. Its sign remains negative when the other free coordinate
ranges over a field of odd cardinality.
-/

def dilate : Fˣ →* Perm F where
  toFun u := u.mulLeft
  map_one' := by
    apply Equiv.ext
    intro x
    exact one_mul x
  map_mul' u v := by
    apply Equiv.ext
    intro x
    exact mul_assoc (u : F) (v : F) x

theorem moved {u : Fˣ} (hu : u ≠ 1) (x : F) : dilate u x ≠ x ↔ x ≠ 0 := by
  change u.val * x ≠ x ↔ _
  constructor
  · intro he hc
    exact he (by rw [hc, mul_zero])
  intro hx he
  exact hu (Units.ext (mul_right_cancel₀ hx (he.trans (one_mul x).symm)))

theorem dilate_cycle {u : Fˣ} (hu : u ≠ 1)
    (hg : Function.Surjective (u ^ · : ℤ → Fˣ)) : (dilate u).IsCycle := by
  refine ⟨1, (moved hu 1).mpr one_ne_zero, ?_⟩
  intro y hy
  obtain ⟨n, hn⟩ := hg (Units.mk0 y ((moved hu y).mp hy))
  refine ⟨n, ?_⟩
  dsimp only at hn
  rw [← map_zpow, hn]
  exact mul_one y

theorem generator (hp : 3 < p) :
    ∃ u : Fˣ, u ≠ 1 ∧ Function.Surjective (u ^ · : ℤ → Fˣ) := by
  obtain ⟨u, hg⟩ : ∃ u : Fˣ, Function.Surjective (u ^ · : ℤ → Fˣ) :=
    IsCyclic.exists_zpow_surjective
  refine ⟨u, ?_, hg⟩
  intro he
  have hc : 1 < Fintype.card Fˣ := by rw [ZMod.card_units]; omega
  let := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨x, hx⟩ := exists_ne (1 : Fˣ)
  obtain ⟨n, hn⟩ := hg x
  dsimp only at hn
  exact hx (hn.symm.trans (by rw [he, _root_.one_zpow]))

def scaleRow (u : Fˣ) : Perm D := Equiv.prodCongrLeft fun _ => dilate u

theorem odd_scale (hp : 3 < p) : ∃ u : Fˣ, Perm.sign (scaleRow u) = -1 := by
  obtain ⟨u, hu, hg⟩ := generator hp
  have he : (dilate u).support = univ.erase 0 := by
    ext x
    simp [moved hu]
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ho' : Even (p - 1) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  have hs := (dilate_cycle hu hg).sign
  rw [he, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, ho'.neg_one_pow] at hs
  refine ⟨u, ?_⟩
  rw [scaleRow, Perm.sign_prodCongrLeft]
  simp only [hs, prod_const, card_univ, ZMod.card, ho.neg_one_pow]

/-!
## A borrowed third field register

Commuting the Toffoli operation with translation of a third
register multiplies the translation function by one coordinate.
The third register may be arbitrary and is restored exactly.
-/

def extend : Perm D →* Perm T where
  toFun e := Equiv.prodCongr e (Equiv.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

def slide (f : F → F) : Perm T := extend (horizontal f)

def swapXZ (p : ℕ) : Perm ((ZMod p × ZMod p) × ZMod p) where
  toFun r := ((r.2, r.1.2), r.1.1)
  invFun r := ((r.2, r.1.2), r.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def multiply (p : ℕ) : Perm ((ZMod p × ZMod p) × ZMod p) where
  toFun r := ((r.1.1 + r.1.2 * r.2, r.1.2), r.2)
  invFun r := ((r.1.1 - r.1.2 * r.2, r.1.2), r.2)
  left_inv _ := by simp
  right_inv _ := by simp

def extra (f : F → F) : Perm T := swapXZ p * slide f * swapXZ p

theorem extra_action (f : F → F) (x y z : F) :
    extra f ((x, y), z) = ((x, y), z + f y) := rfl

theorem next_power (f : F → F) :
    multiply p * extra f = slide (fun y => f y * y) * (extra f * multiply p) := by
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  change ((x + y * (z + f y), y), z + f y) = ((x + y * z + f y * y, y), z + f y)
  rw [mul_add, mul_comm y (f y), add_assoc]

structure Arithmetic (H : Subgroup (Perm T)) : Prop where
  shifts : ∀ c : F, slide (fun _ => c) ∈ H
  scale : ∀ u : Fˣ, extend (scaleRow u) ∈ H
  swap : extend (exchange p) ∈ H
  spare : swapXZ p ∈ H
  toffoli : multiply p ∈ H

/-!
## A three-cycle from two crossing translations

The horizontal and vertical lines have a unique intersection.
Their commutator therefore moves only the origin and its two
neighbors. Jordan's theorem supplies the alternating group.
-/

def point (p : ℕ) : ZMod p → ZMod p := fun x => if x = 0 then 1 else 0

def corner (p : ℕ) : Perm (ZMod p × ZMod p) :=
  Equiv.swap (0, 0) (0, 1) * Equiv.swap (0, 0) (1, 0)

theorem corner_three : (corner p).IsThreeCycle :=
  Equiv.Perm.isThreeCycle_swap_mul_swap_same (by simp) (by simp) (by simp)

theorem corner_fixed (x y : F) (h : (x, y) ≠ (0, 0))
    (h₁ : (x, y) ≠ (0, 1)) (h₂ : (x, y) ≠ (1, 0)) : corner p (x, y) = (x, y) := by
  rw [corner, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne h h₂, swap_apply_of_ne_of_ne h h₁]

theorem commute_at_corner :
    horizontal (point p) * vertical (point p) =
      corner p * (vertical (point p) * horizontal (point p)) := by
  apply Equiv.ext
  rintro ⟨x, y⟩
  change (x + point p (y + point p x), y + point p x) =
    corner p (x + point p y, y + point p (x + point p y))
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · simp [point, hy, corner]
    by_cases hy' : y + 1 = 0
    · simp [point, hy, hy', corner, swap_apply_def]
    have h : y + 1 ≠ 1 := by simpa using hy
    simp only [point, ↓reduceIte, ite_eq_right hy, zero_add]
    rw [ite_eq_right hy', corner_fixed _ _ (by simp [hy']) (by simp [h]) (by simp)]
  by_cases hy : y = 0
  · subst y
    by_cases hx' : x + 1 = 0
    · simp [point, hx, hx', corner, swap_apply_def]
    have h : x + 1 ≠ 1 := by simpa using hx
    simp only [point, ↓reduceIte, ite_eq_right hx, zero_add]
    rw [ite_eq_right hx', corner_fixed _ _ (by simp [hx']) (by simp) (by simp [h])]
  simp only [point, ite_eq_right hx, ite_eq_right hy, add_zero]
  exact (corner_fixed _ _ (by simp [hx]) (by simp [hx]) (by simp [hy])).symm

theorem Lines.alternating {H : Subgroup (Perm D)} (h : Lines H) :
    alternatingGroup D ≤ H := by
  apply Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    h.primitive corner_three
  have hr := h.rows (point p)
  have hc := h.columns (point p)
  have he := H.mul_mem hr hc
  rw [commute_at_corner] at he
  simpa only [mul_inv_cancel_right] using H.mul_mem he (H.inv_mem (H.mul_mem hc hr))

/-!
## Every permutation of two prime-field registers

Once the alternating group is available, one odd dilation
covers its other coset.
-/

theorem Lines.all {H : Subgroup (Perm D)} (h : Lines H) (hp : 3 < p)
    (hs : ∀ u : Fˣ, scaleRow u ∈ H) (e : Perm D) : e ∈ H := by
  rcases Int.units_eq_one_or (Perm.sign e) with he | he
  · exact h.alternating (Equiv.Perm.mem_alternatingGroup.mpr he)
  obtain ⟨u, hu⟩ := odd_scale hp
  have hm : scaleRow u * e ∈ H := by
    apply h.alternating
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, hu, he, neg_mul_neg, one_mul]
  simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem (hs u)) hm

/-!
## Classical plane permutations from the gates of section 4.2

Iterating the multiplication identity gives every monomial. A
finite interpolation then gives independent row translations.
The resulting permutation acts as identity on the borrowed qudit.
-/

section

variable {H : Subgroup (Perm ((ZMod p × ZMod p) × ZMod p))}

theorem Arithmetic.successor (h : Arithmetic H) {f : F → F} (hf : slide f ∈ H) :
    slide (fun y => f y * y) ∈ H := by
  have he : extra f ∈ H := H.mul_mem (H.mul_mem h.spare hf) h.spare
  have hc := H.mul_mem h.toffoli he
  rw [next_power] at hc
  simpa only [mul_inv_cancel_right] using H.mul_mem hc (H.inv_mem (H.mul_mem he h.toffoli))

theorem Arithmetic.monomial (h : Arithmetic H) (c : F) (n : ℕ) :
    slide (fun y => c * y ^ n) ∈ H := by
  induction n with
  | zero => simpa using h.shifts c
  | succ n ih => simpa only [pow_succ, mul_assoc] using h.successor ih

theorem slide_add (f g : F → F) :
    slide (fun y => f y + g y) = slide g * slide f := by
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  change ((x + (f y + g y), y), z) = ((x + f y + g y, y), z)
  rw [add_assoc]

theorem Arithmetic.polynomial (h : Arithmetic H) (P : Polynomial F) :
    slide (fun y => P.eval y) ∈ H := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add, slide_add]
    exact H.mul_mem hg hf
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact h.monomial a n

theorem Arithmetic.row (h : Arithmetic H) (f : F → F) : slide f ∈ H := by
  let P := Lagrange.interpolate univ id f
  have he : (fun y => P.eval y) = f :=
    funext fun y => Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (mem_univ y)
  exact he ▸ h.polynomial P

theorem Arithmetic.all (h : Arithmetic H) (hp : 3 < p) (e : Perm D) :
    extend e ∈ H := by
  have hl : Lines (H.comap extend) := ⟨h.row, h.swap⟩
  exact hl.all hp h.scale e

end

/-!
## The two-register intermediate gate set of section 6.3

The last coordinate admits a phase and a weighted Fourier gate.
All classical permutations will use a third register, returned
identically on every branch.
-/

section

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

def plane (p : ℕ) [Fact p.Prime] :
    Set (Matrix.unitaryGroup (ZMod p × ZMod p) ℂ) :=
  Set.range permutation ∪ Set.range phase ∪ Set.range fourier

theorem plane_finite : (plane p).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

theorem plane_inverse : ∀ g ∈ plane p, g⁻¹ ∈ plane p := by
  rintro _ ((⟨e, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩)
  · exact .inl (.inl ⟨e⁻¹, permutation_inv e⟩)
  · exact .inl (.inr ⟨-c, (phase_inverse c).symm⟩)
  exact .inr ⟨-c, (fourier_inverse c).symm⟩

def packed : U₂ →* U₃ := located (Equiv.refl T)

def permHom (N : Type) [DecidableEq N] [Fintype N] :
    Perm N →* Matrix.unitaryGroup N ℂ where
  toFun := permutation
  map_one' := permutation_one
  map_mul' := permutation_mul

theorem packed_perm (e : Perm D) :
    packed (permutation e) = permutation (extend e) := by
  apply Subtype.ext
  ext ⟨x, a⟩ ⟨y, b⟩
  change factor (Equiv.refl T) (permutation e).val (x, a) (y, b) =
    ReversibleArithmetic.forwardMatrix (extend e) (x, a) (y, b)
  rw [factor_entry, forward_entry]
  change (if a = b then ReversibleArithmetic.forwardMatrix e x y else 0) =
    if (e.symm x, a) = (y, b) then 1 else 0
  rw [forward_entry]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

end

end

end FTQCLean.AharonovBenOr.PrimeGates
