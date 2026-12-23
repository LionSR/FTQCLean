/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Classical
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Threshold
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Universality
import Mathlib.Tactic.DeriveFintype

/-!
# Universal gates on five prime-field registers

Placement of two-register words among five registers, inverses and positive words, and the
elementary hardware of Section 4.2.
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
open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

/-!
## An elementary subfamily of the polynomial gates

The first five constructors are classical on the three ordered
registers. Each of the other two acts on just the second coordinate.
The first and third qudits remain spectators for these two gates.
-/

section

inductive Basic (p : ℕ) [Fact p.Prime]
  | shift (c : ZMod p)
  | scale (u : (ZMod p)ˣ)
  | swapXY
  | swapXZ
  | toffoli
  | phase (c : ZMod p)
  | fourier (c : (ZMod p)ˣ)
  deriving Fintype

def primitive : Basic p → U₃
  | .shift c => permutation (slide (fun _ => c))
  | .scale u => permutation (extend (scaleRow u))
  | .swapXY => permutation (extend (exchange p))
  | .swapXZ => permutation (swapXZ p)
  | .toffoli => permutation (multiply p)
  | .phase c => packed (phase c)
  | .fourier c => packed (fourier c)

variable {K : Subgroup (Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ)}

theorem elementary (h : ∀ g : Basic p, primitive g ∈ K) : Arithmetic (K.comap (permHom T)) :=
  ⟨fun c => h (.shift c), fun u => h (.scale u), h .swapXY, h .swapXZ, h .toffoli⟩

theorem borrow (hp : 3 < p) (h : ∀ g : Basic p, primitive g ∈ K)
    {u : U₂} (hu : u ∈ plane p) : packed u ∈ K := by
  rcases hu with (⟨e, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩
  · rw [packed_perm]
    exact (elementary h).all hp e
  · exact h (.phase c)
  exact h (.fourier c)

end

/-!
## Inverse words using the actual elementary letters

Classical permutations have finite order, and both quantum
families have their inverse in the listed parameter range. The
printed third operation is not needed as an inverse of SUM.
-/

theorem finite_inverse {A B : Type} [Group A] [Finite A] [Group B]
    (f : A →* B) (M : Submonoid B) (g : A) (hg : f g ∈ M) : (f g)⁻¹ ∈ M := by
  have h : f g ^ (orderOf g - 1) = (f g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), ← map_pow, pow_orderOf_eq_one, map_one]
  rw [← h]
  exact M.pow_mem hg _

theorem primitive_inverse (M : Submonoid U₃) (h : ∀ g : Basic p, primitive g ∈ M) :
    ∀ g : Basic p, (primitive g)⁻¹ ∈ M
  | .shift c => finite_inverse (permHom T) M (slide (fun _ => c)) (h (.shift c))
  | .scale u => finite_inverse (permHom T) M (extend (scaleRow u)) (h (.scale u))
  | .swapXY => finite_inverse (permHom T) M (extend (exchange p)) (h .swapXY)
  | .swapXZ => finite_inverse (permHom T) M (swapXZ p) (h .swapXZ)
  | .toffoli => finite_inverse (permHom T) M (multiply p) (h .toffoli)
  | .phase c => by
    rw [primitive, ← map_inv, phase_inverse]
    exact h (.phase (-c))
  | .fourier c => by
    rw [primitive, ← map_inv, fourier_inverse]
    exact h (.fourier (-c))

theorem positive_words {G : Type} [Group G] {S : Set G} (M : Submonoid G)
    (h : ∀ g ∈ S, g ∈ M ∧ g⁻¹ ∈ M) {x : G}
    (hx : x ∈ Subgroup.closure S) : x ∈ M ∧ x⁻¹ ∈ M := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact ⟨M.one_mem, by rw [inv_one]; exact M.one_mem⟩
  | mul x y _ _ a b =>
    exact ⟨M.mul_mem a.1 b.1, by rw [_root_.mul_inv_rev]; exact M.mul_mem b.2 a.2⟩
  | inv x _ a => exact ⟨a.2, by rw [inv_inv]; exact a.1⟩

section

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

/-!
## An ordered triple among five physical field registers

The two active coordinates are extended by one borrowed coordinate.
The remaining two are acted on by the identity. The equivalence
is only a reordering of the five coordinates.
-/

abbrev Rest := Unit ⊕ Fin 2

abbrev Slot := Fin 5 ≃ Fin 2 ⊕ Rest

def splitRest (X : Type) : (Rest → X) ≃ X × (Fin 2 → X) :=
  (Equiv.sumArrowEquivProdArrow Unit (Fin 2) X).trans
    ((Equiv.funUnique Unit X).prodCongr (Equiv.refl _))

def active (X : Type) (e : Slot) : (Fin 5 → X) ≃ ((X × X) × X) × (Fin 2 → X) :=
  (cut X e).trans (((finTwoArrowEquiv X).prodCongr (splitRest X)).trans
    (Equiv.prodAssoc _ _ _).symm)

theorem compose (e : Slot) (u : U₂) :
    located (active F e) (packed u) =
      located (cut F e) (relabel (finTwoArrowEquiv F) u) := by
  apply Subtype.ext
  ext x y
  change factor (active F e) (factor (Equiv.refl T) u.val) x y =
    factor (cut F e) (relabel (finTwoArrowEquiv F) u).val x y
  rw [factor_entry, factor_entry, factor_entry, relabel_apply, Matrix.submatrix_apply]
  let i := cut F e x
  let j := cut F e y
  let s := splitRest F
  let a := finTwoArrowEquiv F
  change (if (s i.2).2 = (s j.2).2 then
      if (s i.2).1 = (s j.2).1 then u.val (a i.1) (a j.1) else 0 else 0) =
    if i.2 = j.2 then u.val (a i.1) (a j.1) else 0
  have he : i.2 = j.2 ↔ (s i.2).1 = (s j.2).1 ∧ (s i.2).2 = (s j.2).2 :=
    s.injective.eq_iff.symm.trans Prod.ext_iff
  split_ifs <;> grind

def native (p : ℕ) [Fact p.Prime] : Set (Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ) :=
  Set.range fun x : Slot × Basic p => located (active (ZMod p) x.1) (primitive x.2)

theorem native_finite : (native p).Finite := Set.finite_range _

section

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

/-!
## The elementary hardware of section 4.2

The third controlled operation in the printed list sends the
second coordinate to the first minus the second. Omit the
separate inverse of SUM and keep the one-site storage location.
-/

def listed : (polynomialAlphabet p).Symbol → Prop
  | .inl ⟨_, .minus⟩ => False
  | _ => True

def printed (p : ℕ) [Fact p.Prime] : Alphabet (fieldPorts p) where
  Symbol := {g : (polynomialAlphabet p).Symbol // listed g}
  input g := (polynomialAlphabet p).input g.val
  output g := (polynomialAlphabet p).output g.val
  gate g := (polynomialAlphabet p).gate g.val
  complete g := (polynomialAlphabet p).complete g.val

theorem bounded : (printed p).Bounded 3 := fun g => polynomial_bounded p g.val

theorem third : listed (p := p) (.inl ⟨true, .reflect⟩) ∧
    ¬listed (p := p) (.inl ⟨true, .minus⟩) :=
  ⟨trivial, id⟩

def single (g : FieldGate p false) : Program (printed p) C₁ C₁ :=
  Program.vertex (G := printed p) ⟨.inl ⟨_, g⟩, by cases g <;> trivial⟩
    (cell p).unpack (cell p).unpack

def exchangePair (p : ℕ) [Fact p.Prime] :
    Program (printed p) (twoCells p) (twoCells p) :=
  Program.vertex (G := printed p) ⟨.inl ⟨true, .swap⟩, trivial⟩
    (twoCells p).unpack (twoCells p).unpack

def toffoli (p : ℕ) [Fact p.Prime] :
    Program (printed p) (threeCells p) (threeCells p) :=
  Program.vertex (G := printed p) ⟨.inr Extra.toffoli, trivial⟩
    (threeCells p).unpack (threeCells p).unpack

def turn (c : Fˣ) : Program (printed p) C₁ C₁ :=
  Program.vertex (G := printed p) ⟨.inr (Extra.fourier c), trivial⟩
    (cell p).unpack (cell p).unpack

/-!
## Ideal matrices on the actual elementary ports

Two-site ports use Option Unit. The wiring from a pair of
individual ports preserves the order of the values.
-/

theorem single_exact (g : FieldGate p false) :
    (single g).Exact (g.matrix.submatrix (cell p).unpack.symm (cell p).unpack.symm) :=
  Program.vertex_exact (G := printed p) ⟨.inl ⟨_, g⟩, by cases g <;> trivial⟩ _ _ _ rfl

theorem idle_exact : (single (.idle : FieldGate p false)).Exact 1 := by
  intro A ha
  rw [single_exact _ A ha]
  exact Matrix.submatrix_one_equiv (cell p).unpack.symm

theorem shift_exact (a : F) :
    (single (.shift a)).Exact (permutation (Equiv.addRight a)).val :=
  fun _ h => (single_exact _ _ h).trans (Program.exposed_perm (cell p).unpack _)

theorem scale_exact (u : Fˣ) :
    (single (.scale u)).Exact (permutation (dilate u)).val :=
  fun _ h => (single_exact _ _ h).trans (Program.exposed_perm (cell p).unpack _)

theorem exchange_exact : (exchangePair p).Exact (permutation (exchange p)).val := by
  have h := Program.vertex_exact (G := printed p) ⟨.inl ⟨true, .swap⟩, trivial⟩
    (twoCells p).unpack (twoCells p).unpack (FieldGate.matrix (p := p) .swap) rfl
  exact fun _ ht => (h _ ht).trans (Program.exposed_perm (twoCells p).unpack _)

def product (p : ℕ) [Fact p.Prime] : Perm ((ZMod p × ZMod p) × ZMod p) :=
  controlledAdd (fun x : ZMod p × ZMod p => x.1 * x.2)

theorem toffoli_exact : (toffoli p).Exact (permutation (product p)).val := by
  have h := Program.vertex_exact (G := printed p) ⟨.inr Extra.toffoli, trivial⟩
    (threeCells p).unpack (threeCells p).unpack (forwardMatrix (productShift p)) rfl
  exact fun _ ht => (h _ ht).trans (Program.exposed_perm (threeCells p).unpack _)

theorem turn_exact (c : Fˣ) : (turn c).Exact (weightedFourier p c) := by
  have h := Program.vertex_exact (G := printed p) ⟨.inr (Extra.fourier c), trivial⟩
    (cell p).unpack (cell p).unpack (rotation c) rfl
  exact h

/-!
## Wiring the three active qudits

All coordinate changes in this module are port assignments
at both ends of an actual physical location. SWAP is charged
even when only the order of two active sites changes.
-/

section

variable (p)

abbrev Layer := Program (printed p) C₃ C₃

def firstTwo : Wiring C₃ (threeCells p) :=
  (PolynomialMachine.pairPorts p).pair (Wiring.refl _)

def outside : Wiring C₃ C₃ :=
  let e := Wiring.assoc (cell p) (cell p) (cell p)
  e.trans (((Wiring.refl _).pair (Wiring.flip _ _)).trans e.symm)

def cycle : Wiring C₃ (threeCells p) :=
  (Wiring.assoc (cell p) (cell p) (cell p)).trans
    ((Wiring.flip _ _).trans (firstTwo p))

def wait := single (.idle : FieldGate p false)

def left : Layer p :=
  ((exchangePair p).par (wait p) rfl).route (firstTwo p) (firstTwo p)

def ends : Layer p :=
  (left p).route (outside p) (outside p)

def mulAdd : Layer p :=
  (toffoli p).route (cycle p) (cycle p)

variable {p}

theorem left_exact : (left p).Exact (primitive .swapXY).val := by
  have h := (exchange_exact (p := p)).par idle_exact rfl
  rw [← CSSGates.identity_perm (X := F), CSSGates.parallel_perm] at h
  exact h.route (firstTwo p) (firstTwo p)

theorem ends_exact : (ends p).Exact (primitive .swapXZ).val := by
  have h := left_exact.route (outside p) (outside p)
  exact fun _ ht => (h _ ht).trans
    (CSSGates.transport_perm (outside p).basis (extend (exchange p)))

theorem mulAdd_exact : (mulAdd p).Exact (primitive .toffoli).val := by
  have h := toffoli_exact.route (cycle p) (cycle p)
  exact fun _ ht => (h _ ht).trans (CSSGates.transport_perm (cycle p).basis (product p))

end

/-!
## A check on the third instruction of section 4.2

On (0,1) the printed operation produces (0,-1), whereas
undoing addition would leave the second entry equal to one.
-/

theorem reflected_ne_inverse (hp : 2 < p) :
    FieldGate.reflected p ≠ (controlledAdd (id : F → F)).symm := by
  intro h
  have he := congrArg (fun e : Perm D => (e (0, 1)).2) h
  change (0 : F) - 1 = 1 - 0 at he
  rw [zero_sub, sub_zero] at he
  have ht : (↑(2 : ℕ) : F) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
    exact he
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    ((ZMod.natCast_eq_zero_iff _ _).mp ht)

theorem real_binary : (root 2).im = 0 := by
  have he : star (root 2) = root 2 := by
    rw [root, GenPauli.star_addChar]
    exact congrArg (QuditPauli.phaseChar 2) (by decide : -(1 : ZMod 2) = 1)
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

end

/-!
## Running each two-site word in a five-site group

Each ordered pair is given one of the three remaining qudits as
the borrowed register. No initial value of that register is used.
-/

def pairSet (p : ℕ) [Fact p.Prime] :
    Set (Matrix.unitaryGroup (Fin 2 → ZMod p) ℂ) :=
  relabel (finTwoArrowEquiv (ZMod p)) '' plane p

theorem plane_at (hp : 3 < p) {K : Subgroup U₅} (h : native p ⊆ K) :
    placements (Fin 5) Rest (pairSet p) ⊆ (K : Set U₅) := by
  rintro _ ⟨e, _, ⟨u, hu, rfl⟩, rfl⟩
  rw [← compose]
  let H := K.comap (located (active F e))
  have hm (g : Basic p) : primitive g ∈ H :=
    h (show located (active F e) (primitive g) ∈ native p from ⟨(e, g), rfl⟩)
  exact borrow hp hm hu

theorem projective (hp : 3 < p) (hu : Universal (plane p)) :
    Dense (Subgroup.closure (native p ∪ ScalarSet W) : Set U₅) := by
  let e : Slot := Fintype.equivOfCardEq (by decide)
  have hs : Universal (pairSet p) := hu.relabeling (finTwoArrowEquiv F)
  have h5 := (hs.extension e).projective
  apply h5.mono
  let H := Subgroup.closure (native p ∪ ScalarSet W)
  change Subgroup.closure _ ≤ H
  rw [Subgroup.closure_le]
  have hh : native p ⊆ (H : Set U₅) := fun _ h => Subgroup.subset_closure (.inl h)
  exact Set.union_subset (plane_at hp hh) (fun _ h => Subgroup.subset_closure (.inr h))

/-!
## Density with forward words and a symmetric presentation

The native set contains only actual instructions. Adjoints in
the inverse-closed presentation can all be implemented by
positive words on those instructions.
-/

theorem native_inverse {M : Submonoid U₅} (h : native p ⊆ M) {g : U₅}
    (hg : g ∈ native p) : g⁻¹ ∈ M := by
  obtain ⟨⟨e, t⟩, rfl⟩ := hg
  let f := located (active F e)
  have hm (x : Basic p) : primitive x ∈ M.comap f :=
    h (show f (primitive x) ∈ native p from ⟨(e, x), rfl⟩)
  have hu : f ((primitive t)⁻¹) ∈ M := primitive_inverse _ hm t
  rw [map_inv] at hu
  exact hu

theorem inverse_word {g : U₅} (hg : g ∈ native p) :
    g⁻¹ ∈ Submonoid.closure (native p) :=
  native_inverse Submonoid.subset_closure hg

theorem positive (hp : 3 < p) (hu : Universal (plane p)) :
    Dense (Submonoid.closure (native p ∪ ScalarSet W) : Set U₅) := by
  let S := native p ∪ ScalarSet W
  let M := Submonoid.closure S
  have hm (g : U₅) (hg : g ∈ S) : g ∈ M ∧ g⁻¹ ∈ M := by
    refine ⟨Submonoid.subset_closure hg, ?_⟩
    rcases hg with hg | ⟨z, hz⟩
    · exact native_inverse (fun _ he => Submonoid.subset_closure (Or.inl he)) hg
    apply Submonoid.subset_closure
    right
    refine ⟨star z, ?_⟩
    rw [coe_inv', hz, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  exact (projective hp hu).mono (fun _ h => (positive_words M hm h).1)

def symmetric (p : ℕ) [Fact p.Prime] : Set (Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ) :=
  native p ∪ Inv.inv '' native p

theorem symmetric_finite : (symmetric p).Finite :=
  native_finite.union (native_finite.image _)

theorem universal_of_plane (hp : 3 < p) (hu : Universal (plane p)) :
    Universal (symmetric p) := by
  constructor
  · rintro _ (hg | ⟨g, hg, rfl⟩)
    · exact .inr ⟨_, hg, rfl⟩
    rw [inv_inv]
    exact .inl hg
  apply (projective hp hu).mono
  exact Subgroup.closure_mono (Set.union_subset_union_left _ Set.subset_union_left)

end

end

end FTQCLean.AharonovBenOr.PrimeGates
