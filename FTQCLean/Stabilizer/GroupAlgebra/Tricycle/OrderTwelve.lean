/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Quotient

/-!
# Unconditional `d_Z ≤ d_X` on `V₄ × ℤ₃` and Every Finite Abelian Group of Order `≤ 15`

This module proves Menon et al. (arXiv:2508.10714v2), Theorem `thm::dzdx` (`d_Z ≤ d_X` and
`d = d_Z`) unconditionally on `V₄ × ℤ₃ = (ℤ₂ × ℤ₂) × ℤ₃` (`|G| = 12`, `36` qubits) and
therefore across **every** finite abelian group of order at most `15` (pushing the smallest
possible open abelian group order from `12` to `16`):

1. **Semisimple splitting `𝔽₂[V₄ × ℤ₃] ≅ 𝔽₂[V₄] × 𝔽₄[V₄]`** via orthogonal idempotents
   `e₀ = 1 + t + t²` and `e₁ = t + t²`, reducing `IsPrincipalTriple`, `ker H_X`, and `im H_Zᵀ`
   to `2 × 2` linear algebra over `𝔽₂` and `𝔽₄` on `m_K / (K • J_K) ≅ K²`.
2. **Theorem A (`e₁`-non-principal ⇒ `d_Z ≤ 4`)**: whenever the `𝔽₄[V₄]` projection of
   `(a, b, c)` is non-principal, explicit `Z`-logical witnesses of weight `≤ 4` yield
   `(groupCode a b c).zDistance ≤ 4`, hence `d_Z ≤ d_X` via
   `Tricycle.zDistance_le_xDistance_of_xDistance_le_three`.
3. **Theorem B1 (`e₀`-non-principal and two `e₁`-components in `m₁` ⇒ `d_Z ≤ 4`)**: whenever
   the `𝔽₂[V₄]` projection is non-principal and at least two of the `𝔽₄[V₄]` projections lie in
   the augmentation ideal `m₁`, explicit two-block `Z`-logical witnesses of weight `≤ 4` yield
   `(groupCode a b c).zDistance ≤ 4`, hence `d_Z ≤ d_X`.
4. **Theorem B2 (`e₀`-non-principal and at least two `e₁`-components units ⇒ `d_Z ≤ d_X`)**:
   combines `d_X ≤ 3` (`TricycleWeightThree`), odd `d_X` (`TricycleWeightThree`), `d_X ≥ 6`
   (`d_Z ≤ 6` from `TricycleQuotient`), and a short `d_X = 4` analysis forcing even block weights
   `(2, 2, 0)` and yielding explicit weight-`≤ 4` `Z`-logicals.
5. **Unconditional `|G| ≤ 15` (`Tricycle.zDistance_le_xDistance_of_card_le_fifteen`)**: combines
   `|G| ≤ 11` (`TricycleOrderEight`), `|G| = 12` (either `|G[2]| ≤ 2` or `G ≃+ V₄ × ℤ₃`), and
   `|G| ∈ {13, 14, 15}` (all have `4 ∤ |G|`, hence `|G[2]| ≤ 2`).
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 1: Finite field `𝔽₄` and `2 × 2` algebra of `K[V₄]` -/

section FieldF4AndV4

private inductive F4 : Type
  | zero
  | one
  | w
  | w2
  deriving DecidableEq

private def F4.equivFin : F4 ≃ Fin 4 where
  toFun
    | .zero => 0
    | .one => 1
    | .w => 2
    | .w2 => 3
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .one
    | ⟨2, _⟩ => .w
    | ⟨3, _⟩ => .w2
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype F4 := Fintype.ofEquiv (Fin 4) F4.equivFin.symm

private def F4.add : F4 → F4 → F4
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .zero
  | .one, .w => .w2
  | .one, .w2 => .w
  | .w, .one => .w2
  | .w, .w => .zero
  | .w, .w2 => .one
  | .w2, .one => .w
  | .w2, .w => .one
  | .w2, .w2 => .zero

private def F4.mul : F4 → F4 → F4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .w, .w => .w2
  | .w, .w2 => .one
  | .w2, .w => .one
  | .w2, .w2 => .w

private def F4.inv : F4 → F4
  | .zero => .zero
  | .one => .one
  | .w => .w2
  | .w2 => .w

private instance : Zero F4 := ⟨.zero⟩
private instance : One F4 := ⟨.one⟩
private instance : Add F4 := ⟨F4.add⟩
private instance : Mul F4 := ⟨F4.mul⟩
private instance : Neg F4 := ⟨id⟩
private instance : Sub F4 := ⟨F4.add⟩

private instance : CommRing F4 where
  zero := .zero
  one := .one
  add := F4.add
  neg := id
  sub := F4.add
  mul := F4.mul
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

private theorem two_eq_zero_f4 : (2 : F4) = 0 := by decide

private theorem f4_mul_inv {c : F4} (hc : c ≠ 0) : c * F4.inv c = 1 := by
  cases c
  · exact absurd rfl hc
  · rfl
  · rfl
  · rfl

private theorem f4_mul_eq_zero {a b : F4} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

private theorem f4_cube_eq_one {c : F4} (hc : c ≠ 0) : c * (c * c) = 1 := by
  cases c
  · exact absurd rfl hc
  · rfl
  · rfl
  · rfl

private theorem f4_inv_eq_sq (c : F4) : F4.inv c = c * c := by
  cases c <;> rfl

private theorem f2_cases_t12 (x : F2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : F2, y = 0 ∨ y = 1) x

private theorem two_eq_zero_f2_t12 : (2 : F2) = 0 := by decide

private def omegaPow : ZMod 3 → F4
  | ⟨0, _⟩ => .one
  | ⟨1, _⟩ => .w
  | ⟨2, _⟩ => .w2

private theorem omegaPow_zero : omegaPow 0 = 1 := rfl

private theorem omegaPow_add (x y : ZMod 3) :
    omegaPow (x + y) = omegaPow x * omegaPow y := by
  fin_cases x <;> fin_cases y <;> rfl

private theorem omegaPow_ne_zero (x : ZMod 3) : omegaPow x ≠ 0 := by
  fin_cases x <;> decide

private theorem exists_omegaPow_eq {c : F4} (hc : c ≠ 0) : ∃ k : ZMod 3, omegaPow k = c := by
  cases c
  · exact absurd rfl hc
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem exists_omegaPow_mul_add_zero {a b : F4} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ k : ZMod 3, a + b * omegaPow k = 0 := by
  obtain ⟨k, hk⟩ := exists_omegaPow_eq (c := a * F4.inv b) (fun h => by
    rcases f4_mul_eq_zero h with rfl | hinv
    · exact ha rfl
    · have := f4_mul_inv hb; rw [hinv, mul_zero] at this; exact (by decide : (0 : F4) ≠ 1) this)
  refine ⟨k, ?_⟩
  rw [hk]
  have h1 : b * (a * F4.inv b) = a := by
    calc b * (a * F4.inv b) = a * (b * F4.inv b) := by ring
      _ = a * 1 := by rw [f4_mul_inv hb]
      _ = a := mul_one a
  rw [h1]
  cases a <;> rfl

private def f2ToF4 : F2 →+* F4 where
  toFun c := if c = 0 then 0 else 1
  map_one' := by decide
  map_mul' x y := by rcases f2_cases_t12 x with rfl | rfl <;>
    rcases f2_cases_t12 y with rfl | rfl <;> decide
  map_zero' := by decide
  map_add' x y := by rcases f2_cases_t12 x with rfl | rfl <;>
    rcases f2_cases_t12 y with rfl | rfl <;> decide

private abbrev V4 := ZMod 2 × ZMod 2
private abbrev V4Z3 := V4 × ZMod 3

private theorem v4_cases (v : V4) :
    v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by
  revert v; decide

private theorem zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  revert t; decide

private theorem sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ t : ZMod 3, f t = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private theorem v4_zero_def : ((0 : ZMod 2), (0 : ZMod 2)) = (0 : V4) := rfl

private theorem v4_zero_add (v : V4) : ((0 : ZMod 2), (0 : ZMod 2)) + v = v := zero_add v

private theorem v4_add_zero (v : V4) : v + (0, 0) = v := add_zero v

private theorem v4_add_self (v : V4) : v + v = 0 := by
  revert v; decide

private theorem coeff_add_apply {K G : Type*} [CommRing K] (r s : AddMonoidAlgebra K G) (g : G) :
    (r + s).coeff g = r.coeff g + s.coeff g := rfl

private theorem coeff_smul_apply {K G : Type*} [CommRing K] (c : K) (r : AddMonoidAlgebra K G)
    (g : G) : (c • r).coeff g = c * r.coeff g := rfl

private theorem coeff_single_apply {K G : Type*} [CommRing K] [DecidableEq G] (u v : G) (c : K) :
    (AddMonoidAlgebra.single u c).coeff v = if u = v then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem coeff_sum_apply {K G ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → AddMonoidAlgebra K G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_apply, ih]

private noncomputable def augV4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) : K :=
  r.coeff (0, 0) + r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1)

private noncomputable def coordV4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) : K × K :=
  (r.coeff (1, 0) + r.coeff (1, 1), r.coeff (0, 1) + r.coeff (1, 1))

private def det2 {K : Type*} [CommRing K] (p q : K × K) : K :=
  p.1 * q.2 + p.2 * q.1

private noncomputable def socleV4 (K : Type*) [CommRing K] : AddMonoidAlgebra K V4 :=
  AddMonoidAlgebra.single (0, 0) (1 : K) + AddMonoidAlgebra.single (1, 0) 1 +
    AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1

private theorem sum_v4 {M : Type*} [AddCommMonoid M] (f : V4 → M) :
    ∑ v : V4, f v = f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1) := by
  have hu : (Finset.univ : Finset V4) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private theorem coeff_mul_v4 {K : Type*} [CommRing K] (r s : AddMonoidAlgebra K V4) (v : V4) :
    (r * s).coeff v = ∑ x : V4, r.coeff x * s.coeff (v + x) := by
  have hsum : ∀ u : AddMonoidAlgebra K V4, u = ∑ x : V4, AddMonoidAlgebra.single x (u.coeff x) :=
    fun u => by
      have h := AddMonoidAlgebra.sum_coeff_single u
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
      exact h.symm
  conv_lhs => rw [hsum r, hsum s, Finset.sum_mul]
  rw [coeff_sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, coeff_sum_apply]
  rw [Finset.sum_eq_single (v + x)]
  · rw [AddMonoidAlgebra.single_mul_single, coeff_single_apply]
    have hx : x + (v + x) = v := by
      rw [add_comm v x, ← add_assoc, v4_add_self, zero_add]
    simp only [hx, ↓reduceIte]
  · intro y _ hne
    rw [AddMonoidAlgebra.single_mul_single, coeff_single_apply]
    have hne' : x + y ≠ v := fun h => hne (by
      have := congrArg (x + ·) h
      rw [← add_assoc, v4_add_self, zero_add, add_comm] at this
      exact this)
    simp only [hne', ↓reduceIte]
  · simp

private theorem coeff_socleV4 {K : Type*} [CommRing K] (v : V4) :
    (socleV4 K).coeff v = 1 := by
  simp only [socleV4, coeff_add_apply, coeff_single_apply]
  rcases v4_cases v with rfl | rfl | rfl | rfl <;>
    simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]

private theorem add_self_k {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (x : K) :
    x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

private theorem augV4_zero {K : Type*} [CommRing K] : augV4 (0 : AddMonoidAlgebra K V4) = 0 := by
  simp [augV4]

private theorem augV4_add {K : Type*} [CommRing K] (r s : AddMonoidAlgebra K V4) :
    augV4 (r + s) = augV4 r + augV4 s := by
  simp only [augV4, coeff_add_apply]; ring

private theorem augV4_single {K : Type*} [CommRing K] (v : V4) (c : K) :
    augV4 (AddMonoidAlgebra.single v c) = c := by
  simp only [augV4, coeff_single_apply]
  rcases v4_cases v with rfl | rfl | rfl | rfl <;>
    simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]

private theorem augV4_mul {K : Type*} [CommRing K] (r s : AddMonoidAlgebra K V4) :
    augV4 (r * s) = augV4 r * augV4 s := by
  simp only [augV4, coeff_mul_v4, sum_v4]
  have h1 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (0, 0) := by decide
  have h2 : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) := by decide
  have h3 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (0, 1) := by decide
  have h4 : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (1, 1) := by decide
  have h5 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (1, 0) := by decide
  have h6 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) := by decide
  have h7 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) := by decide
  have h8 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) := by decide
  have h9 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (0, 1) := by decide
  have h10 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) := by decide
  have h11 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) := by decide
  have h12 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) := by decide
  have h13 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (1, 1) := by decide
  have h14 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) := by decide
  have h15 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) := by decide
  have h16 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  ring

private theorem augV4_eq_augAlg (r : AddMonoidAlgebra F2 V4) : augV4 r = augAlg r := by
  dsimp only [augAlg, augV4]
  rw [sum_v4]

private theorem sq_v4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (r : AddMonoidAlgebra K V4) :
    r * r = AddMonoidAlgebra.single (0, 0) (augV4 r * augV4 r) := by
  ext v
  rw [coeff_mul_v4, sum_v4, coeff_single_apply]
  rcases v4_cases v with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, augV4]
    have h1 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (0, 0) := by decide
    have h2' : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) := by decide
    have h3 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (0, 1) := by decide
    have h4 : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (1, 1) := by decide
    rw [h1, h2', h3, h4]
    have hc : ∀ a b : K, (a + b) * (a + b) = a * a + b * b := fun a b => by
      calc (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by ring
        _ = a * a + b * b := by rw [add_self_k h2, add_zero]
    rw [hc, hc, hc]
  · simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide, ↓reduceIte]
    have h5 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (1, 0) := by decide
    have h6 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) := by decide
    have h7 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) := by decide
    have h8 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) := by decide
    rw [h5, h6, h7, h8]
    calc _ = (r.coeff (0, 0) * r.coeff (1, 0) + r.coeff (0, 0) * r.coeff (1, 0)) +
        (r.coeff (0, 1) * r.coeff (1, 1) + r.coeff (0, 1) * r.coeff (1, 1)) := by ring
      _ = 0 := by rw [add_self_k h2, add_self_k h2, add_zero]
  · simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide, ↓reduceIte]
    have h9 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (0, 1) := by decide
    have h10 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) := by decide
    have h11 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) := by decide
    have h12 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) := by decide
    rw [h9, h10, h11, h12]
    calc _ = (r.coeff (0, 0) * r.coeff (0, 1) + r.coeff (0, 0) * r.coeff (0, 1)) +
        (r.coeff (1, 0) * r.coeff (1, 1) + r.coeff (1, 0) * r.coeff (1, 1)) := by ring
      _ = 0 := by rw [add_self_k h2, add_self_k h2, add_zero]
  · simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide, ↓reduceIte]
    have h13 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (1, 1) := by decide
    have h14 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) := by decide
    have h15 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) := by decide
    have h16 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) := by decide
    rw [h13, h14, h15, h16]
    calc _ = (r.coeff (0, 0) * r.coeff (1, 1) + r.coeff (0, 0) * r.coeff (1, 1)) +
        (r.coeff (1, 0) * r.coeff (0, 1) + r.coeff (1, 0) * r.coeff (0, 1)) := by ring
      _ = 0 := by rw [add_self_k h2, add_self_k h2, add_zero]

private theorem mul_self_eq_zero_of_augV4_zero {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {r : AddMonoidAlgebra K V4} (hr : augV4 r = 0) : r * r = 0 := by
  rw [sq_v4 h2, hr, zero_mul, AddMonoidAlgebra.single_zero]

private theorem mul_inv_v4_f2 {r : AddMonoidAlgebra F2 V4} (hr : augV4 r ≠ 0) :
    r * r = 1 := by
  have h1 : augV4 r = 1 := (f2_cases_t12 (augV4 r)).resolve_left hr
  rw [sq_v4 two_eq_zero_f2_t12, h1, mul_one, AddMonoidAlgebra.one_def]; rfl

private theorem mul_inv_v4_f4 {r : AddMonoidAlgebra F4 V4} (hr : augV4 r ≠ 0) :
    r * (augV4 r • r) = 1 := by
  rw [mul_smul_comm, sq_v4 two_eq_zero_f4]
  ext v
  rw [coeff_smul_apply, AddMonoidAlgebra.one_def, coeff_single_apply, coeff_single_apply]
  rcases v4_cases v with rfl | rfl | rfl | rfl
  · simp [v4_zero_def, f4_cube_eq_one hr]
  · simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
      show (0 : V4) ≠ (1, 0) by decide]
  · simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
      show (0 : V4) ≠ (0, 1) by decide]
  · simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
      show (0 : V4) ≠ (1, 1) by decide]

private theorem mul_socleV4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) :
    r * socleV4 K = augV4 r • socleV4 K := by
  ext v
  rw [coeff_mul_v4, sum_v4]
  change _ = augV4 r * (socleV4 K).coeff v
  simp only [coeff_socleV4, mul_one, augV4]

private theorem mul_eq_det_smul_socleV4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {r s : AddMonoidAlgebra K V4} (hr : augV4 r = 0) (hs : augV4 s = 0) :
    r * s = det2 (coordV4 r) (coordV4 s) • socleV4 K := by
  have hr0 : r.coeff (0, 0) = r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1) := by
    have h := congrArg (· + (r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1))) hr
    simp only [augV4, zero_add] at h
    calc r.coeff (0, 0) = r.coeff (0, 0) + ((r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1)) +
          (r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1))) := by
            rw [add_self_k h2, add_zero]
      _ = r.coeff (0, 0) + r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1) +
          (r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1)) := by ring
      _ = r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1) := h
  have hs0 : s.coeff (0, 0) = s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1) := by
    have h := congrArg (· + (s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1))) hs
    simp only [augV4, zero_add] at h
    calc s.coeff (0, 0) = s.coeff (0, 0) + ((s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1)) +
          (s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1))) := by
            rw [add_self_k h2, add_zero]
      _ = s.coeff (0, 0) + s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1) +
          (s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1)) := by ring
      _ = s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1) := h
  ext v
  change (r * s).coeff v = det2 (coordV4 r) (coordV4 s) * (socleV4 K).coeff v
  rw [coeff_mul_v4, sum_v4, coeff_socleV4, mul_one, det2, coordV4, coordV4]
  have htwo : ∀ a : K, a + a = 0 := add_self_k h2
  rcases v4_cases v with rfl | rfl | rfl | rfl
  · have h1 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (0, 0) := by decide
    have h2' : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) := by decide
    have h3 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (0, 1) := by decide
    have h4 : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (1, 1) := by decide
    rw [h1, h2', h3, h4, hr0, hs0]
    have hexp :
        (r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1)) *
            (s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1)) +
          r.coeff (1, 0) * s.coeff (1, 0) + r.coeff (0, 1) * s.coeff (0, 1) +
          r.coeff (1, 1) * s.coeff (1, 1) =
        (r.coeff (1, 0) + r.coeff (1, 1)) * (s.coeff (0, 1) + s.coeff (1, 1)) +
          (r.coeff (0, 1) + r.coeff (1, 1)) * (s.coeff (1, 0) + s.coeff (1, 1)) +
        (r.coeff (1, 0) * s.coeff (1, 0) + r.coeff (1, 0) * s.coeff (1, 0)) +
        (r.coeff (0, 1) * s.coeff (0, 1) + r.coeff (0, 1) * s.coeff (0, 1)) := by ring
    rw [hexp, htwo, htwo, add_zero, add_zero]
  · have h5 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (1, 0) := by decide
    have h6 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) := by decide
    have h7 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) := by decide
    have h8 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) := by decide
    rw [h5, h6, h7, h8, hr0, hs0]
    calc _ = (r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1)) * s.coeff (1, 0) +
          r.coeff (1, 0) * (s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1)) +
          r.coeff (0, 1) * s.coeff (1, 1) + r.coeff (1, 1) * s.coeff (0, 1) +
          (r.coeff (1, 1) * s.coeff (1, 1) + r.coeff (1, 1) * s.coeff (1, 1)) := by
            rw [htwo, add_zero]
      _ = (r.coeff (1, 0) + r.coeff (1, 1)) * (s.coeff (0, 1) + s.coeff (1, 1)) +
          (r.coeff (0, 1) + r.coeff (1, 1)) * (s.coeff (1, 0) + s.coeff (1, 1)) +
          (r.coeff (1, 0) * s.coeff (1, 0) + r.coeff (1, 0) * s.coeff (1, 0)) := by ring
      _ = _ := by rw [htwo, add_zero]
  · have h9 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (0, 1) := by decide
    have h10 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) := by decide
    have h11 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) := by decide
    have h12 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) := by decide
    rw [h9, h10, h11, h12, hr0, hs0]
    calc _ = (r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1)) * s.coeff (0, 1) +
          r.coeff (1, 0) * s.coeff (1, 1) +
          r.coeff (0, 1) * (s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1)) +
          r.coeff (1, 1) * s.coeff (1, 0) +
          (r.coeff (1, 1) * s.coeff (1, 1) + r.coeff (1, 1) * s.coeff (1, 1)) := by
            rw [htwo, add_zero]
      _ = (r.coeff (1, 0) + r.coeff (1, 1)) * (s.coeff (0, 1) + s.coeff (1, 1)) +
          (r.coeff (0, 1) + r.coeff (1, 1)) * (s.coeff (1, 0) + s.coeff (1, 1)) +
          (r.coeff (0, 1) * s.coeff (0, 1) + r.coeff (0, 1) * s.coeff (0, 1)) := by ring
      _ = _ := by rw [htwo, add_zero]
  · have h13 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (1, 1) := by decide
    have h14 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) := by decide
    have h15 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) := by decide
    have h16 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) := by decide
    rw [h13, h14, h15, h16, hr0, hs0]
    have hexp :
        (r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1)) * s.coeff (1, 1) +
          r.coeff (1, 0) * s.coeff (0, 1) + r.coeff (0, 1) * s.coeff (1, 0) +
          r.coeff (1, 1) * (s.coeff (1, 0) + s.coeff (0, 1) + s.coeff (1, 1)) =
        (r.coeff (1, 0) + r.coeff (1, 1)) * (s.coeff (0, 1) + s.coeff (1, 1)) +
          (r.coeff (0, 1) + r.coeff (1, 1)) * (s.coeff (1, 0) + s.coeff (1, 1)) := by ring
    rw [hexp]

private theorem coordV4_zero {K : Type*} [CommRing K] :
    coordV4 (0 : AddMonoidAlgebra K V4) = (0, 0) := by
  simp [coordV4]

private theorem coordV4_add {K : Type*} [CommRing K] (r s : AddMonoidAlgebra K V4) :
    coordV4 (r + s) = ((coordV4 r).1 + (coordV4 s).1, (coordV4 r).2 + (coordV4 s).2) := by
  ext <;> simp only [coordV4, coeff_add_apply] <;> ring

private theorem coordV4_smul {K : Type*} [CommRing K] (c : K) (r : AddMonoidAlgebra K V4) :
    coordV4 (c • r) = (c * (coordV4 r).1, c * (coordV4 r).2) := by
  ext <;> simp only [coordV4, coeff_smul_apply] <;> ring

private theorem coordV4_socleV4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0) :
    coordV4 (socleV4 K) = (0, 0) := by
  ext <;> simp only [coordV4, coeff_socleV4, add_self_k h2]

private theorem coordV4_single_00 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) c) = (0, 0) := by
  ext <;> simp only [coordV4, coeff_single_apply,
    show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
    show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
    show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide, ↓reduceIte, add_zero]

private theorem coordV4_single_10 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((1 : ZMod 2), (0 : ZMod 2)) c) = (c, 0) := by
  ext <;> simp only [coordV4, coeff_single_apply,
    show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
    show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide, ↓reduceIte, add_zero]

private theorem coordV4_single_01 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) c) = (0, c) := by
  ext <;> simp only [coordV4, coeff_single_apply,
    show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
    show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide, ↓reduceIte, add_zero]

private theorem coordV4_single_11 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((1 : ZMod 2), (1 : ZMod 2)) c) = (c, c) := by
  ext <;> simp only [coordV4, coeff_single_apply,
    show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
    show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide, ↓reduceIte, zero_add]

private theorem mul_single_zero_v4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) (c : K) :
    r * AddMonoidAlgebra.single (0, 0) c = c • r := by
  ext v
  rw [coeff_smul_apply, coeff_mul_v4, sum_v4]
  have h0 : ∀ x : V4, (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) c).coeff
      (v + x) = if x = v then c else 0 := fun x => by
    rw [coeff_single_apply]
    by_cases hxv : x = v
    · subst hxv; rw [v4_add_self, v4_zero_def]; simp only [↓reduceIte]
    · have hne : ((0 : ZMod 2), (0 : ZMod 2)) ≠ v + x := fun heq => hxv (by
        have := congrArg (v + ·) heq.symm
        rw [← add_assoc, v4_add_self, zero_add, v4_add_zero] at this
        exact this)
      simp only [hne, hxv, ↓reduceIte]
  simp_rw [h0]
  rcases v4_cases v with rfl | rfl | rfl | rfl <;>
    simp [mul_comm, show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]

private theorem coordV4_mul {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {r : AddMonoidAlgebra K V4} (hr : augV4 r = 0) (u : AddMonoidAlgebra K V4) :
    coordV4 (r * u) = (augV4 u * (coordV4 r).1, augV4 u * (coordV4 r).2) := by
  let u0 : AddMonoidAlgebra K V4 := u + AddMonoidAlgebra.single (0, 0) (augV4 u)
  have hu0 : augV4 u0 = 0 := by
    dsimp only [u0]
    rw [augV4_add, augV4_single, add_self_k h2]
  have hu_eq : u = AddMonoidAlgebra.single (0, 0) (augV4 u) + u0 := by
    dsimp only [u0]
    ext v
    simp only [coeff_add_apply]
    calc u.coeff v = u.coeff v + ((AddMonoidAlgebra.single (0, 0) (augV4 u)).coeff v +
          (AddMonoidAlgebra.single (0, 0) (augV4 u)).coeff v) := by
            rw [add_self_k h2, add_zero]
      _ = _ := by ring
  conv_lhs => rw [hu_eq]
  rw [mul_add, mul_single_zero_v4, mul_eq_det_smul_socleV4 h2 hr hu0, coordV4_add,
    coordV4_smul, coordV4_smul, coordV4_socleV4 h2]
  ext <;> simp only [mul_zero, add_zero]

private theorem eq_smul_socleV4_of_augV4_zero_of_coordV4_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) {r : AddMonoidAlgebra K V4} (hr : augV4 r = 0)
    (hc : coordV4 r = (0, 0)) : r = r.coeff (1, 1) • socleV4 K := by
  have h10 : r.coeff (1, 0) = r.coeff (1, 1) := by
    have h := congrArg Prod.fst hc
    dsimp only [coordV4] at h
    calc r.coeff (1, 0) = r.coeff (1, 0) + (r.coeff (1, 1) + r.coeff (1, 1)) := by
          rw [add_self_k h2, add_zero]
      _ = (r.coeff (1, 0) + r.coeff (1, 1)) + r.coeff (1, 1) := by ring
      _ = r.coeff (1, 1) := by rw [h, zero_add]
  have h01 : r.coeff (0, 1) = r.coeff (1, 1) := by
    have h := congrArg Prod.snd hc
    dsimp only [coordV4] at h
    calc r.coeff (0, 1) = r.coeff (0, 1) + (r.coeff (1, 1) + r.coeff (1, 1)) := by
          rw [add_self_k h2, add_zero]
      _ = (r.coeff (0, 1) + r.coeff (1, 1)) + r.coeff (1, 1) := by ring
      _ = r.coeff (1, 1) := by rw [h, zero_add]
  have h00 : r.coeff (0, 0) = r.coeff (1, 1) := by
    have h := congrArg (· + r.coeff (1, 1)) hr
    simp only [augV4, h10, h01, zero_add] at h
    calc r.coeff (0, 0) = r.coeff (0, 0) + (r.coeff (1, 1) + r.coeff (1, 1)) +
          (r.coeff (1, 1) + r.coeff (1, 1)) := by
            rw [add_self_k h2, add_zero, add_zero]
      _ = r.coeff (0, 0) + r.coeff (1, 1) + r.coeff (1, 1) + r.coeff (1, 1) + r.coeff (1, 1) := by
            ring
      _ = r.coeff (1, 1) := h
  ext v
  rw [coeff_smul_apply, coeff_socleV4, mul_one]
  rcases v4_cases v with rfl | rfl | rfl | rfl
  · exact h00
  · exact h10
  · exact h01
  · rfl

private theorem det2_self {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (p : K × K) :
    det2 p p = 0 := by
  dsimp only [det2]
  rw [mul_comm p.2 p.1, add_self_k h2]

private theorem det2_comm {K : Type*} [CommRing K] (p q : K × K) :
    det2 p q = det2 q p := by
  dsimp only [det2]; ring

/-- Characterization of non-principal triples in `K[V₄]` (for `K = 𝔽₂` or `K = 𝔽₄`). -/
private theorem not_isPrincipalTriple_v4_of_det_ne_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0)
    {a b c : AddMonoidAlgebra K V4}
    (ha : augV4 a = 0) (hb : augV4 b = 0) (hc : augV4 c = 0)
    (hdet : det2 (coordV4 a) (coordV4 b) ≠ 0 ∨ det2 (coordV4 a) (coordV4 c) ≠ 0 ∨
      det2 (coordV4 b) (coordV4 c) ≠ 0) :
    ¬ IsPrincipalTriple a b c := by
  rintro ⟨g, a', b', c', u, v, w, hga, hgb, hgc, hbez⟩
  have hg : augV4 g = 0 := by
    rw [← hbez, augV4_add, augV4_add, augV4_mul, augV4_mul, augV4_mul, ha, hb, hc]
    simp only [zero_mul, add_zero]
  have hca := coordV4_mul h2 hg a'
  have hcb := coordV4_mul h2 hg b'
  have hcc := coordV4_mul h2 hg c'
  rw [← hga] at hca; rw [← hgb] at hcb; rw [← hgc] at hcc
  have hscale : ∀ α β : K, det2 (α * (coordV4 g).1, α * (coordV4 g).2)
      (β * (coordV4 g).1, β * (coordV4 g).2) = 0 := fun α β => by
    dsimp only [det2]
    calc α * (coordV4 g).1 * (β * (coordV4 g).2) + α * (coordV4 g).2 * (β * (coordV4 g).1)
        = α * β * (coordV4 g).1 * (coordV4 g).2 + α * β * (coordV4 g).1 * (coordV4 g).2 := by
            ring
      _ = 0 := add_self_k h2 _
  rcases hdet with hd | hd | hd
  · rw [hca, hcb] at hd; exact hd (hscale _ _)
  · rw [hca, hcc] at hd; exact hd (hscale _ _)
  · rw [hcb, hcc] at hd; exact hd (hscale _ _)

/-- Converse: if `(a, b, c)` is non-principal in `K[V₄]`, then `augV4 a = augV4 b = augV4 c = 0`
and at least one of the three `2 × 2` determinants of `coordV4` is nonzero. -/
private theorem augV4_zero_and_exists_det_ne_zero_of_not_isPrincipalTriple_v4
    {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (hmul0 : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    (hinv : ∀ c : K, c ≠ 0 → ∃ d : K, c * d = 1)
    (hunit : ∀ r : AddMonoidAlgebra K V4, augV4 r ≠ 0 → ∃ ri, r * ri = 1)
    {a b c : AddMonoidAlgebra K V4}
    (hnotP : ¬ IsPrincipalTriple a b c) :
    augV4 a = 0 ∧ augV4 b = 0 ∧ augV4 c = 0 ∧
      (det2 (coordV4 a) (coordV4 b) ≠ 0 ∨ det2 (coordV4 a) (coordV4 c) ≠ 0 ∨
        det2 (coordV4 b) (coordV4 c) ≠ 0) := by
  have ha : augV4 a = 0 := by
    by_contra hne
    obtain ⟨ai, hai⟩ := hunit a hne
    exact hnotP ⟨a, 1, b * ai, c * ai, 1, 0, 0, by ring,
      by calc b = b * (a * ai) := by rw [hai, mul_one]
              _ = a * (b * ai) := by ring,
      by calc c = c * (a * ai) := by rw [hai, mul_one]
              _ = a * (c * ai) := by ring, by ring⟩
  have hb : augV4 b = 0 := by
    by_contra hne
    obtain ⟨bi, hbi⟩ := hunit b hne
    exact hnotP ⟨b, a * bi, 1, c * bi, 0, 1, 0,
      by calc a = a * (b * bi) := by rw [hbi, mul_one]
              _ = b * (a * bi) := by ring, by ring,
      by calc c = c * (b * bi) := by rw [hbi, mul_one]
              _ = b * (c * bi) := by ring, by ring⟩
  have hc : augV4 c = 0 := by
    by_contra hne
    obtain ⟨ci, hci⟩ := hunit c hne
    exact hnotP ⟨c, a * ci, b * ci, 1, 0, 0, 1,
      by calc a = a * (c * ci) := by rw [hci, mul_one]
              _ = c * (a * ci) := by ring,
      by calc b = b * (c * ci) := by rw [hci, mul_one]
              _ = c * (b * ci) := by ring, by ring, by ring⟩
  refine ⟨ha, hb, hc, ?_⟩
  by_contra hdet
  push Not at hdet
  rcases hdet with ⟨hab, hac, hbc⟩
  apply hnotP
  -- Helper: if g ∈ m has coordV4 g ≠ 0 and det2(coordV4 g, coordV4 h) = 0, then g divides h.
  have hdvd : ∀ g h : AddMonoidAlgebra K V4, augV4 g = 0 → augV4 h = 0 →
      coordV4 g ≠ (0, 0) → det2 (coordV4 g) (coordV4 h) = 0 → ∃ q, h = g * q := by
    intro g h hg hh hcg hdg
    -- Find α : K with coordV4 h = α • coordV4 g, and v ∈ m with g * v = socleV4 K.
    have hex_sc : ∃ α : K, coordV4 h = (α * (coordV4 g).1, α * (coordV4 g).2) := by
      by_cases hg1 : (coordV4 g).1 ≠ 0
      · obtain ⟨d, hd⟩ := hinv (coordV4 g).1 hg1
        refine ⟨(coordV4 h).1 * d, ?_⟩
        ext
        · calc (coordV4 h).1 = (coordV4 h).1 * ((coordV4 g).1 * d) := by rw [hd, mul_one]
            _ = (coordV4 h).1 * d * (coordV4 g).1 := by ring
        · dsimp only [det2] at hdg
          have h2eq : (coordV4 g).1 * (coordV4 h).2 = (coordV4 g).2 * (coordV4 h).1 := by
            calc (coordV4 g).1 * (coordV4 h).2
                = (coordV4 g).1 * (coordV4 h).2 +
                    ((coordV4 g).2 * (coordV4 h).1 + (coordV4 g).2 * (coordV4 h).1) := by
                  rw [add_self_k h2, add_zero]
              _ = ((coordV4 g).1 * (coordV4 h).2 + (coordV4 g).2 * (coordV4 h).1) +
                    (coordV4 g).2 * (coordV4 h).1 := by ring
              _ = (coordV4 g).2 * (coordV4 h).1 := by rw [hdg, zero_add]
          calc (coordV4 h).2 = (coordV4 h).2 * ((coordV4 g).1 * d) := by rw [hd, mul_one]
            _ = ((coordV4 g).1 * (coordV4 h).2) * d := by ring
            _ = ((coordV4 g).2 * (coordV4 h).1) * d := by rw [h2eq]
            _ = (coordV4 h).1 * d * (coordV4 g).2 := by ring
      · push Not at hg1
        have hg2 : (coordV4 g).2 ≠ 0 := fun h2' => hcg (Prod.ext hg1 h2')
        obtain ⟨d, hd⟩ := hinv (coordV4 g).2 hg2
        refine ⟨(coordV4 h).2 * d, ?_⟩
        ext
        · dsimp only [det2] at hdg
          rw [hg1, zero_mul, zero_add] at hdg
          have hh1 : (coordV4 h).1 = 0 := (hmul0 _ _ hdg).resolve_left hg2
          rw [hh1, hg1, mul_zero]
        · calc (coordV4 h).2 = (coordV4 h).2 * ((coordV4 g).2 * d) := by rw [hd, mul_one]
            _ = (coordV4 h).2 * d * (coordV4 g).2 := by ring
    obtain ⟨α, hα⟩ := hex_sc
    have hdiff_aug : augV4 (h + α • g) = 0 := by
      rw [augV4_add, hh, zero_add]
      change α * g.coeff (0, 0) + α * g.coeff (1, 0) + α * g.coeff (0, 1) + α * g.coeff (1, 1) = 0
      calc _ = α * augV4 g := by simp only [augV4]; ring
        _ = 0 := by rw [hg, mul_zero]
    have hdiff_coord : coordV4 (h + α • g) = (0, 0) := by
      rw [coordV4_add, coordV4_smul, hα]
      ext <;> exact add_self_k h2 _
    have hdiff_soc := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 hdiff_aug hdiff_coord
    -- Find v with augV4 v = 0 and g * v = socleV4 K.
    have hex_v : ∃ v : AddMonoidAlgebra K V4, g * v = socleV4 K := by
      by_cases hg1 : (coordV4 g).1 ≠ 0
      · obtain ⟨d, hd⟩ := hinv (coordV4 g).1 hg1
        let v : AddMonoidAlgebra K V4 :=
          AddMonoidAlgebra.single (0, 0) d + AddMonoidAlgebra.single (0, 1) d
        have hv : augV4 v = 0 := by
          dsimp only [v]; rw [augV4_add, augV4_single, augV4_single, add_self_k h2]
        have hcv : coordV4 v = (0, d) := by
          dsimp only [v]
          rw [coordV4_add, coordV4_single_00, coordV4_single_01]; simp
        refine ⟨v, ?_⟩
        rw [mul_eq_det_smul_socleV4 h2 hg hv, hcv, det2, mul_zero, add_zero, hd, one_smul]
      · push Not at hg1
        have hg2 : (coordV4 g).2 ≠ 0 := fun h2' => hcg (Prod.ext hg1 h2')
        obtain ⟨d, hd⟩ := hinv (coordV4 g).2 hg2
        let v : AddMonoidAlgebra K V4 :=
          AddMonoidAlgebra.single (0, 0) d + AddMonoidAlgebra.single (1, 0) d
        have hv : augV4 v = 0 := by
          dsimp only [v]; rw [augV4_add, augV4_single, augV4_single, add_self_k h2]
        have hcv : coordV4 v = (d, 0) := by
          dsimp only [v]
          rw [coordV4_add, coordV4_single_00, coordV4_single_10]; simp
        refine ⟨v, ?_⟩
        rw [mul_eq_det_smul_socleV4 h2 hg hv, hcv, det2, mul_zero, zero_add, hd, one_smul]
    obtain ⟨v, hv⟩ := hex_v
    let β := (h + α • g).coeff (1, 1)
    refine ⟨AddMonoidAlgebra.single (0, 0) α + β • v, ?_⟩
    rw [mul_add, mul_smul_comm, hv, mul_single_zero_v4, ← hdiff_soc]
    ext w
    simp only [coeff_add_apply]
    calc h.coeff w = h.coeff w + ((α • g).coeff w + (α • g).coeff w) := by
          rw [add_self_k h2, add_zero]
      _ = _ := by ring
  by_cases hca : coordV4 a ≠ (0, 0)
  · obtain ⟨b', hb'⟩ := hdvd a b ha hb hca hab
    obtain ⟨c', hc'⟩ := hdvd a c ha hc hca hac
    exact ⟨a, 1, b', c', 1, 0, 0, by ring, hb', hc', by ring⟩
  · push Not at hca
    by_cases hcb : coordV4 b ≠ (0, 0)
    · obtain ⟨a', ha'⟩ := hdvd b a hb ha hcb (by rw [det2_comm]; exact hab)
      obtain ⟨c', hc'⟩ := hdvd b c hb hc hcb hbc
      exact ⟨b, a', 1, c', 0, 1, 0, ha', by ring, hc', by ring⟩
    · push Not at hcb
      by_cases hcc : coordV4 c ≠ (0, 0)
      · obtain ⟨a', ha'⟩ := hdvd c a hc ha hcc (by rw [det2_comm]; exact hac)
        obtain ⟨b', hb'⟩ := hdvd c b hc hb hcc (by rw [det2_comm]; exact hbc)
        exact ⟨c, a', b', 1, 0, 0, 1, ha', hb', by ring, by ring⟩
      · push Not at hcc
        let cA := a.coeff (1, 1)
        let cB := b.coeff (1, 1)
        let cC := c.coeff (1, 1)
        have haS : a = cA • socleV4 K :=
          eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 ha hca
        have hbS : b = cB • socleV4 K :=
          eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 hb hcb
        have hcS : c = cC • socleV4 K :=
          eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 hc hcc
        by_cases ha0 : cA ≠ 0
        · obtain ⟨d, hd⟩ := hinv cA ha0
          refine ⟨a, 1, AddMonoidAlgebra.single (0, 0) (cB * d),
            AddMonoidAlgebra.single (0, 0) (cC * d), 1, 0, 0, by ring, ?_, ?_, by ring⟩
          · rw [hbS, haS, mul_comm, mul_smul_comm, mul_socleV4, augV4_single, smul_smul]
            congr 1
            calc cB = cB * (cA * d) := by rw [hd, mul_one]
              _ = cA * (cB * d) := by ring
          · rw [hcS, haS, mul_comm, mul_smul_comm, mul_socleV4, augV4_single, smul_smul]
            congr 1
            calc cC = cC * (cA * d) := by rw [hd, mul_one]
              _ = cA * (cC * d) := by ring
        · push Not at ha0
          rw [ha0, zero_smul] at haS
          by_cases hb0 : cB ≠ 0
          · obtain ⟨d, hd⟩ := hinv cB hb0
            refine ⟨b, 0, 1, AddMonoidAlgebra.single (0, 0) (cC * d),
              0, 1, 0, by rw [haS, mul_zero], by ring, ?_, by ring⟩
            rw [hcS, hbS, mul_comm, mul_smul_comm, mul_socleV4, augV4_single, smul_smul]
            congr 1
            calc cC = cC * (cB * d) := by rw [hd, mul_one]
              _ = cB * (cC * d) := by ring
          · push Not at hb0
            rw [hb0, zero_smul] at hbS
            exact ⟨c, 0, 0, 1, 0, 0, 1, by rw [haS, mul_zero], by rw [hbS, mul_zero],
              by ring, by ring⟩

/-- **Rule 1 (`im H_Zᵀ` augmentation rule)**: when `a, b, c ∈ m_K`, every coordinate of
`im H_Zᵀ(K[V₄])` has `augV4 = 0`. -/
private theorem augV4_eq_zero_of_im_hZ_v4 {K : Type*} [CommRing K]
    {a b c z0 z1 z2 : AddMonoidAlgebra K V4}
    (ha : augV4 a = 0) (hb : augV4 b = 0) (hc : augV4 c = 0)
    (him : ∃ u v w : AddMonoidAlgebra K V4,
      z0 = c * u + b * w ∧ z1 = c * v + a * w ∧ z2 = a * u + b * v) :
    augV4 z0 = 0 ∧ augV4 z1 = 0 ∧ augV4 z2 = 0 := by
  obtain ⟨u, v, w, h0, h1, h2⟩ := him
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, augV4_add, augV4_mul, augV4_mul, hc, hb, zero_mul, zero_mul, add_zero]
  · rw [h1, augV4_add, augV4_mul, augV4_mul, hc, ha, zero_mul, zero_mul, add_zero]
  · rw [h2, augV4_add, augV4_mul, augV4_mul, ha, hb, zero_mul, zero_mul, add_zero]

/-- **Rule 2 (`im H_Zᵀ` 2-block rule when `det2 (coordV4 a) (coordV4 b) ≠ 0`)**:
any `(z0, z1, 0) ∈ im H_Zᵀ(K[V₄])` satisfies `coordV4 z0 = λ • coordV4 b` and
`coordV4 z1 = λ • coordV4 a` for a single scalar `λ : K`. -/
private theorem coordV4_of_im_hZ_v4_zero_two {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (hmul0 : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    {a b c z0 z1 : AddMonoidAlgebra K V4}
    (ha : augV4 a = 0) (hb : augV4 b = 0) (hc : augV4 c = 0)
    (hdet : det2 (coordV4 a) (coordV4 b) ≠ 0)
    (him : ∃ u v w : AddMonoidAlgebra K V4,
      z0 = c * u + b * w ∧ z1 = c * v + a * w ∧ (0 : AddMonoidAlgebra K V4) = a * u + b * v) :
    ∃ l : K, coordV4 z0 = (l * (coordV4 b).1, l * (coordV4 b).2) ∧
      coordV4 z1 = (l * (coordV4 a).1, l * (coordV4 a).2) := by
  obtain ⟨u, v, w, h0, h1, h2'⟩ := him
  have hc2 := congrArg coordV4 h2'
  rw [coordV4_zero, coordV4_add, coordV4_mul h2 ha, coordV4_mul h2 hb] at hc2
  have he1 : 0 = augV4 u * (coordV4 a).1 + augV4 v * (coordV4 b).1 := by
    simpa using congrArg Prod.fst hc2
  have he2 : 0 = augV4 u * (coordV4 a).2 + augV4 v * (coordV4 b).2 := by
    simpa using congrArg Prod.snd hc2
  have hu : augV4 u = 0 := by
    have hmul : augV4 u * det2 (coordV4 a) (coordV4 b) = 0 := by
      dsimp only [det2]
      calc augV4 u * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1)
          = augV4 u * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1) +
              (augV4 v * (coordV4 b).1 * (coordV4 b).2 +
                augV4 v * (coordV4 b).1 * (coordV4 b).2) := by
                rw [add_self_k h2, add_zero]
        _ = (augV4 u * (coordV4 a).1 + augV4 v * (coordV4 b).1) * (coordV4 b).2 +
              (augV4 u * (coordV4 a).2 + augV4 v * (coordV4 b).2) * (coordV4 b).1 := by ring
        _ = 0 * (coordV4 b).2 + 0 * (coordV4 b).1 := by rw [← he1, ← he2]
        _ = 0 := by ring
    exact (hmul0 _ _ hmul).resolve_right hdet
  have hv : augV4 v = 0 := by
    have hmul : augV4 v * det2 (coordV4 a) (coordV4 b) = 0 := by
      dsimp only [det2]
      calc augV4 v * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1)
          = augV4 v * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1) +
              (augV4 u * (coordV4 a).1 * (coordV4 a).2 +
                augV4 u * (coordV4 a).1 * (coordV4 a).2) := by
                rw [add_self_k h2, add_zero]
        _ = (augV4 u * (coordV4 a).2 + augV4 v * (coordV4 b).2) * (coordV4 a).1 +
              (augV4 u * (coordV4 a).1 + augV4 v * (coordV4 b).1) * (coordV4 a).2 := by ring
        _ = 0 * (coordV4 a).1 + 0 * (coordV4 a).2 := by rw [← he1, ← he2]
        _ = 0 := by ring
    exact (hmul0 _ _ hmul).resolve_right hdet
  refine ⟨augV4 w, ?_, ?_⟩
  · rw [h0, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 hb, hu]
    ext <;> simp
  · rw [h1, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 ha, hv]
    ext <;> simp

/-- **Rule 3 (`im H_Zᵀ` single-block rule on block 2)**: for any non-principal `(a, b, c)` in
`K[V₄]` with `coordV4 c ≠ (0, 0)`, no `(0, 0, z2)` with `coordV4 z2 = coordV4 c` lies in
`im H_Zᵀ(K[V₄])`. -/
private theorem not_im_hZ_v4_block_two_of_coord_eq {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (hmul0 : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    {a b c z2 : AddMonoidAlgebra K V4}
    (ha : augV4 a = 0) (hb : augV4 b = 0) (hc : augV4 c = 0)
    (hdet : det2 (coordV4 a) (coordV4 b) ≠ 0 ∨ det2 (coordV4 a) (coordV4 c) ≠ 0 ∨
      det2 (coordV4 b) (coordV4 c) ≠ 0)
    (hcc : coordV4 c ≠ (0, 0)) (hz2 : coordV4 z2 = coordV4 c)
    (him : ∃ u v w : AddMonoidAlgebra K V4,
      (0 : AddMonoidAlgebra K V4) = c * u + b * w ∧
      (0 : AddMonoidAlgebra K V4) = c * v + a * w ∧ z2 = a * u + b * v) : False := by
  obtain ⟨u, v, w, h0, h1, h2'⟩ := him
  have hc0 := congrArg coordV4 h0
  have hc1 := congrArg coordV4 h1
  have hc2 := congrArg coordV4 h2'
  rw [coordV4_zero, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 hb] at hc0
  rw [coordV4_zero, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 ha] at hc1
  rw [hz2, coordV4_add, coordV4_mul h2 ha, coordV4_mul h2 hb] at hc2
  by_cases hw : augV4 w = 0
  · rw [hw] at hc0 hc1
    simp only [zero_mul, add_zero] at hc0 hc1
    have hu : augV4 u = 0 := by
      by_contra hu0
      apply hcc
      ext
      · exact (hmul0 _ _ (congrArg Prod.fst hc0).symm).resolve_left hu0
      · exact (hmul0 _ _ (congrArg Prod.snd hc0).symm).resolve_left hu0
    have hv : augV4 v = 0 := by
      by_contra hv0
      apply hcc
      ext
      · exact (hmul0 _ _ (congrArg Prod.fst hc1).symm).resolve_left hv0
      · exact (hmul0 _ _ (congrArg Prod.snd hc1).symm).resolve_left hv0
    rw [hu, hv] at hc2
    simp only [zero_mul, add_zero] at hc2
    exact hcc hc2
  · have hdbc : det2 (coordV4 b) (coordV4 c) = 0 := by
      have hm : augV4 w * det2 (coordV4 b) (coordV4 c) = 0 := by
        have e1 : 0 = augV4 u * (coordV4 c).1 + augV4 w * (coordV4 b).1 := by
          simpa using congrArg Prod.fst hc0
        have e2 : 0 = augV4 u * (coordV4 c).2 + augV4 w * (coordV4 b).2 := by
          simpa using congrArg Prod.snd hc0
        dsimp only [det2]
        calc augV4 w * ((coordV4 b).1 * (coordV4 c).2 + (coordV4 b).2 * (coordV4 c).1)
            = augV4 w * ((coordV4 b).1 * (coordV4 c).2 + (coordV4 b).2 * (coordV4 c).1) +
                (augV4 u * (coordV4 c).1 * (coordV4 c).2 +
                  augV4 u * (coordV4 c).1 * (coordV4 c).2) := by
                  rw [add_self_k h2, add_zero]
          _ = (augV4 u * (coordV4 c).1 + augV4 w * (coordV4 b).1) * (coordV4 c).2 +
                (augV4 u * (coordV4 c).2 + augV4 w * (coordV4 b).2) * (coordV4 c).1 := by ring
          _ = 0 * (coordV4 c).2 + 0 * (coordV4 c).1 := by rw [← e1, ← e2]
          _ = 0 := by ring
      exact (hmul0 _ _ hm).resolve_left hw
    have hdac : det2 (coordV4 a) (coordV4 c) = 0 := by
      have hm : augV4 w * det2 (coordV4 a) (coordV4 c) = 0 := by
        have e1 : 0 = augV4 v * (coordV4 c).1 + augV4 w * (coordV4 a).1 := by
          simpa using congrArg Prod.fst hc1
        have e2 : 0 = augV4 v * (coordV4 c).2 + augV4 w * (coordV4 a).2 := by
          simpa using congrArg Prod.snd hc1
        dsimp only [det2]
        calc augV4 w * ((coordV4 a).1 * (coordV4 c).2 + (coordV4 a).2 * (coordV4 c).1)
            = augV4 w * ((coordV4 a).1 * (coordV4 c).2 + (coordV4 a).2 * (coordV4 c).1) +
                (augV4 v * (coordV4 c).1 * (coordV4 c).2 +
                  augV4 v * (coordV4 c).1 * (coordV4 c).2) := by
                  rw [add_self_k h2, add_zero]
          _ = (augV4 v * (coordV4 c).1 + augV4 w * (coordV4 a).1) * (coordV4 c).2 +
                (augV4 v * (coordV4 c).2 + augV4 w * (coordV4 a).2) * (coordV4 c).1 := by ring
          _ = 0 * (coordV4 c).2 + 0 * (coordV4 c).1 := by rw [← e1, ← e2]
          _ = 0 := by ring
      exact (hmul0 _ _ hm).resolve_left hw
    have hdab : det2 (coordV4 a) (coordV4 b) = 0 := by
      -- Since coordV4 c ≠ 0 and both a, b are dependent with c, det2(a, b) = 0.
      have h1' : (coordV4 c).1 * det2 (coordV4 a) (coordV4 b) = 0 := by
        dsimp only [det2] at hdac hdbc ⊢
        calc (coordV4 c).1 * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1)
            = (coordV4 c).1 * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1) +
                ((coordV4 a).1 * (coordV4 b).1 * (coordV4 c).2 +
                  (coordV4 a).1 * (coordV4 b).1 * (coordV4 c).2) := by
                  rw [add_self_k h2, add_zero]
          _ = (coordV4 a).1 * ((coordV4 b).1 * (coordV4 c).2 + (coordV4 b).2 * (coordV4 c).1) +
                (coordV4 b).1 *
                  ((coordV4 a).1 * (coordV4 c).2 + (coordV4 a).2 * (coordV4 c).1) := by ring
          _ = (coordV4 a).1 * 0 + (coordV4 b).1 * 0 := by rw [hdbc, hdac]
          _ = 0 := by ring
      have h2'' : (coordV4 c).2 * det2 (coordV4 a) (coordV4 b) = 0 := by
        dsimp only [det2] at hdac hdbc ⊢
        calc (coordV4 c).2 * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1)
            = (coordV4 c).2 * ((coordV4 a).1 * (coordV4 b).2 + (coordV4 a).2 * (coordV4 b).1) +
                ((coordV4 a).2 * (coordV4 b).2 * (coordV4 c).1 +
                  (coordV4 a).2 * (coordV4 b).2 * (coordV4 c).1) := by
                  rw [add_self_k h2, add_zero]
          _ = (coordV4 b).2 * ((coordV4 a).1 * (coordV4 c).2 + (coordV4 a).2 * (coordV4 c).1) +
                (coordV4 a).2 *
                  ((coordV4 b).1 * (coordV4 c).2 + (coordV4 b).2 * (coordV4 c).1) := by ring
          _ = (coordV4 b).2 * 0 + (coordV4 a).2 * 0 := by rw [hdac, hdbc]
          _ = 0 := by ring
      by_cases hc1' : (coordV4 c).1 ≠ 0
      · exact (hmul0 _ _ h1').resolve_left hc1'
      · push Not at hc1'
        have hc2' : (coordV4 c).2 ≠ 0 := fun h => hcc (Prod.ext hc1' h)
        exact (hmul0 _ _ h2'').resolve_left hc2'
    rcases hdet with h | h | h
    · exact h hdab
    · exact h hdac
    · exact h hdbc

end FieldF4AndV4

/-! ### Part 2: Semisimple splitting `𝔽₂[V₄ × ℤ₃] ≅ 𝔽₂[V₄] × 𝔽₄[V₄]` and block-swap symmetry -/

section RingSplitting

private noncomputable def pi0 : AddMonoidAlgebra F2 V4Z3 →+* AddMonoidAlgebra F2 V4 :=
  AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.fst V4 (ZMod 3))

private noncomputable def pi1 : AddMonoidAlgebra F2 V4Z3 →+* AddMonoidAlgebra F4 V4 where
  toFun r := ∑ p : V4Z3, AddMonoidAlgebra.single p.1 (f2ToF4 (r.coeff p) * omegaPow p.2)
  map_zero' := by simp
  map_one' := by
    rw [AddMonoidAlgebra.one_def]
    rw [Finset.sum_eq_single ((0 : V4), (0 : ZMod 3))]
    · rw [show ((0 : V4), (0 : ZMod 3)) = (0 : V4Z3) from rfl, coeff_single_apply]
      simp only [↓reduceIte, map_one, AddMonoidAlgebra.one_def]
      change AddMonoidAlgebra.single (0 : V4) (1 * omegaPow 0) = AddMonoidAlgebra.single (0 : V4) 1
      rw [omegaPow_zero, mul_one]
    · intro p _ hp
      rw [show (0 : V4Z3) = ((0 : V4), (0 : ZMod 3)) from rfl, coeff_single_apply]
      simp only [Ne.symm hp, ↓reduceIte, map_zero, zero_mul, AddMonoidAlgebra.single_zero]
    · simp
  map_add' r s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_add_apply, map_add, add_mul, AddMonoidAlgebra.single_add]
  map_mul' r s := by
    have hsum : ∀ u : AddMonoidAlgebra F2 V4Z3,
        u = ∑ p : V4Z3, AddMonoidAlgebra.single p (u.coeff p) := fun u => by
      have h := AddMonoidAlgebra.sum_coeff_single u
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
      exact h.symm
    have hlin : ∀ t : Finset V4Z3, ∀ f : V4Z3 → AddMonoidAlgebra F2 V4Z3,
        (∑ p : V4Z3, AddMonoidAlgebra.single p.1
            (f2ToF4 ((∑ q ∈ t, f q).coeff p) * omegaPow p.2)) =
          ∑ q ∈ t, ∑ p : V4Z3, AddMonoidAlgebra.single p.1
            (f2ToF4 ((f q).coeff p) * omegaPow p.2) := fun t f => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [coeff_add_apply, map_add, add_mul, AddMonoidAlgebra.single_add]
    have hsing : ∀ (q : V4Z3) (c : F2),
        (∑ p : V4Z3, AddMonoidAlgebra.single p.1
            (f2ToF4 ((AddMonoidAlgebra.single q c).coeff p) * omegaPow p.2)) =
          AddMonoidAlgebra.single q.1 (f2ToF4 c * omegaPow q.2) := fun q c => by
      rw [Finset.sum_eq_single q]
      · simp only [coeff_single_apply, ↓reduceIte]
      · intro p _ hp
        simp only [coeff_single_apply, Ne.symm hp, ↓reduceIte, map_zero, zero_mul,
          AddMonoidAlgebra.single_zero]
      · simp
    conv_lhs => rw [hsum r, hsum s, Finset.sum_mul]
    rw [hlin]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, hlin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, hsing, AddMonoidAlgebra.single_mul_single,
      Prod.fst_add, Prod.snd_add, map_mul, omegaPow_add]
    congr 1; ring

private theorem pi0_single (v : V4) (t : ZMod 3) (c : F2) :
    pi0 (AddMonoidAlgebra.single (v, t) c) = AddMonoidAlgebra.single v c := by
  simp [pi0, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private theorem pi1_single (v : V4) (t : ZMod 3) (c : F2) :
    pi1 (AddMonoidAlgebra.single (v, t) c) = AddMonoidAlgebra.single v (f2ToF4 c * omegaPow t) := by
  change ∑ p : V4Z3, AddMonoidAlgebra.single p.1
      (f2ToF4 ((AddMonoidAlgebra.single (v, t) c).coeff p) * omegaPow p.2) = _
  rw [Finset.sum_eq_single (v, t)]
  · simp only [coeff_single_apply, ↓reduceIte]
  · intro p _ hp
    simp only [coeff_single_apply, Ne.symm hp, ↓reduceIte, map_zero, zero_mul,
      AddMonoidAlgebra.single_zero]
  · simp

private theorem pi0_toAlg_eq_toAlg_projOdd (f : V4Z3 → F2) :
    pi0 (toAlg f) = toAlg (projOdd f) := by
  have hf : toAlg f = ∑ p : V4Z3, AddMonoidAlgebra.single p (f p) := by
    have h := AddMonoidAlgebra.sum_coeff_single (toAlg f)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun p _ => by rw [coeff_toAlg]
  rw [hf, map_sum]
  ext v
  rw [coeff_sum_apply, coeff_toAlg, projOdd, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pi0_single, coeff_single_apply, ↓reduceIte]
  · intro u _ huv
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [pi0_single, coeff_single_apply, huv, ↓reduceIte]
  · simp

private theorem coeff_pi0_toAlg (f : V4Z3 → F2) (v : V4) :
    (pi0 (toAlg f)).coeff v = f (v, 0) + f (v, 1) + f (v, 2) := by
  rw [pi0_toAlg_eq_toAlg_projOdd, coeff_toAlg, projOdd, sum_zmod3]

private theorem coeff_pi1_toAlg (f : V4Z3 → F2) (v : V4) :
    (pi1 (toAlg f)).coeff v =
      f2ToF4 (f (v, 0)) + f2ToF4 (f (v, 1)) * F4.w + f2ToF4 (f (v, 2)) * F4.w2 := by
  have hf : toAlg f = ∑ p : V4Z3, AddMonoidAlgebra.single p (f p) := by
    have h := AddMonoidAlgebra.sum_coeff_single (toAlg f)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun p _ => by rw [coeff_toAlg]
  rw [hf, map_sum, coeff_sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · rw [sum_zmod3]
    simp only [pi1_single, coeff_single_apply, ↓reduceIte, omegaPow_zero, mul_one]
    rfl
  · intro u _ huv
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [pi1_single, coeff_single_apply, huv, ↓reduceIte]
  · simp

private theorem f2_triple_eq_of_pi0_pi1 (a0 a1 a2 b0 b1 b2 : F2)
    (h0 : a0 + a1 + a2 = b0 + b1 + b2)
    (h1 : f2ToF4 a0 + f2ToF4 a1 * F4.w + f2ToF4 a2 * F4.w2 =
      f2ToF4 b0 + f2ToF4 b1 * F4.w + f2ToF4 b2 * F4.w2) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  revert a0 a1 a2 b0 b1 b2; decide

private theorem eq_of_pi0_eq_of_pi1_eq {r s : AddMonoidAlgebra F2 V4Z3}
    (h0 : pi0 r = pi0 s) (h1 : pi1 r = pi1 s) : r = s := by
  have hr : r = toAlg (fun p => r.coeff p) := by ext p; rw [coeff_toAlg]
  have hs : s = toAlg (fun p => s.coeff p) := by ext p; rw [coeff_toAlg]
  rw [hr, hs] at h0 h1 ⊢
  congr 1
  ext ⟨v, t⟩
  have c0 := congrArg (fun x => x.coeff v) h0
  have c1 := congrArg (fun x => x.coeff v) h1
  rw [coeff_pi0_toAlg, coeff_pi0_toAlg] at c0
  rw [coeff_pi1_toAlg, coeff_pi1_toAlg] at c1
  obtain ⟨e0, e1, e2⟩ := f2_triple_eq_of_pi0_pi1 _ _ _ _ _ _ c0 c1
  rcases zmod3_cases t with rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2

private noncomputable def e0Alg : AddMonoidAlgebra F2 V4Z3 :=
  AddMonoidAlgebra.single ((0, 0), (0 : ZMod 3)) 1 +
    AddMonoidAlgebra.single ((0, 0), 1) 1 + AddMonoidAlgebra.single ((0, 0), 2) 1

private noncomputable def f4ToAlg : F4 → AddMonoidAlgebra F2 V4Z3
  | .zero => 0
  | .one => AddMonoidAlgebra.single ((0, 0), (1 : ZMod 3)) 1 +
      AddMonoidAlgebra.single ((0, 0), 2) 1
  | .w => AddMonoidAlgebra.single ((0, 0), (0 : ZMod 3)) 1 +
      AddMonoidAlgebra.single ((0, 0), 2) 1
  | .w2 => AddMonoidAlgebra.single ((0, 0), (0 : ZMod 3)) 1 +
      AddMonoidAlgebra.single ((0, 0), 1) 1

private theorem pi0_e0Alg : pi0 e0Alg = 1 := by
  dsimp only [e0Alg]
  rw [map_add, map_add, pi0_single, pi0_single, pi0_single, AddMonoidAlgebra.one_def]
  ext v
  simp only [coeff_add_apply, coeff_single_apply]
  rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide

private theorem pi1_e0Alg : pi1 e0Alg = 0 := by
  dsimp only [e0Alg]
  rw [map_add, map_add, pi1_single, pi1_single, pi1_single]
  ext v
  simp only [coeff_add_apply, coeff_single_apply, AddMonoidAlgebra.coeff_zero]
  rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide

private theorem pi0_f4ToAlg (c : F4) : pi0 (f4ToAlg c) = 0 := by
  cases c <;> dsimp only [f4ToAlg]
  · simp
  · rw [map_add, pi0_single, pi0_single]
    ext v; simp only [coeff_add_apply, coeff_single_apply, AddMonoidAlgebra.coeff_zero]
    rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide
  · rw [map_add, pi0_single, pi0_single]
    ext v; simp only [coeff_add_apply, coeff_single_apply, AddMonoidAlgebra.coeff_zero]
    rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide
  · rw [map_add, pi0_single, pi0_single]
    ext v; simp only [coeff_add_apply, coeff_single_apply, AddMonoidAlgebra.coeff_zero]
    rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide

private theorem pi1_f4ToAlg (c : F4) :
    pi1 (f4ToAlg c) = AddMonoidAlgebra.single (0, 0) c := by
  cases c <;> dsimp only [f4ToAlg]
  · simp [show F4.zero = (0 : F4) from rfl]
  · rw [map_add, pi1_single, pi1_single]
    ext v; simp only [coeff_add_apply, coeff_single_apply]
    rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide
  · rw [map_add, pi1_single, pi1_single]
    ext v; simp only [coeff_add_apply, coeff_single_apply]
    rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide
  · rw [map_add, pi1_single, pi1_single]
    ext v; simp only [coeff_add_apply, coeff_single_apply]
    rcases v4_cases v with rfl | rfl | rfl | rfl <;> decide

private noncomputable def combineAlg (r0 : AddMonoidAlgebra F2 V4)
    (r1 : AddMonoidAlgebra F4 V4) : AddMonoidAlgebra F2 V4Z3 :=
  (∑ v : V4, AddMonoidAlgebra.single (v, (0 : ZMod 3)) (r0.coeff v)) * e0Alg +
    ∑ v : V4, AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 * f4ToAlg (r1.coeff v)

private theorem pi0_combineAlg (r0 : AddMonoidAlgebra F2 V4) (r1 : AddMonoidAlgebra F4 V4) :
    pi0 (combineAlg r0 r1) = r0 := by
  dsimp only [combineAlg]
  rw [map_add, map_mul, map_sum, map_sum, pi0_e0Alg, mul_one]
  have h1 : (∑ v : V4, pi0 (AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 *
      f4ToAlg (r1.coeff v))) = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [map_mul, pi0_f4ToAlg, mul_zero]
  rw [h1, add_zero]
  have hr : r0 = ∑ v : V4, AddMonoidAlgebra.single v (r0.coeff v) := by
    have h := AddMonoidAlgebra.sum_coeff_single r0
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  conv_rhs => rw [hr]
  exact Finset.sum_congr rfl fun v _ => pi0_single v 0 (r0.coeff v)

private theorem pi1_combineAlg (r0 : AddMonoidAlgebra F2 V4) (r1 : AddMonoidAlgebra F4 V4) :
    pi1 (combineAlg r0 r1) = r1 := by
  dsimp only [combineAlg]
  rw [map_add, map_mul, pi1_e0Alg, mul_zero, zero_add, map_sum]
  have hr : r1 = ∑ v : V4, AddMonoidAlgebra.single v (r1.coeff v) := by
    have h := AddMonoidAlgebra.sum_coeff_single r1
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  conv_rhs => rw [hr]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, pi1_single, pi1_f4ToAlg, AddMonoidAlgebra.single_mul_single, v4_add_zero,
    show f2ToF4 1 = 1 from rfl, omegaPow_zero, mul_one, one_mul]

private theorem isPrincipalTriple_of_pi0_of_pi1 {a b c : AddMonoidAlgebra F2 V4Z3}
    (h0 : IsPrincipalTriple (pi0 a) (pi0 b) (pi0 c))
    (h1 : IsPrincipalTriple (pi1 a) (pi1 b) (pi1 c)) :
    IsPrincipalTriple a b c := by
  obtain ⟨g0, a0', b0', c0', u0, v0, w0, ha0, hb0, hc0, hbez0⟩ := h0
  obtain ⟨g1, a1', b1', c1', u1, v1, w1, ha1, hb1, hc1, hbez1⟩ := h1
  refine ⟨combineAlg g0 g1, combineAlg a0' a1', combineAlg b0' b1', combineAlg c0' c1',
    combineAlg u0 u1, combineAlg v0 v1, combineAlg w0 w1, ?_, ?_, ?_, ?_⟩
  · apply eq_of_pi0_eq_of_pi1_eq
    · rw [map_mul, pi0_combineAlg, pi0_combineAlg, ha0]
    · rw [map_mul, pi1_combineAlg, pi1_combineAlg, ha1]
  · apply eq_of_pi0_eq_of_pi1_eq
    · rw [map_mul, pi0_combineAlg, pi0_combineAlg, hb0]
    · rw [map_mul, pi1_combineAlg, pi1_combineAlg, hb1]
  · apply eq_of_pi0_eq_of_pi1_eq
    · rw [map_mul, pi0_combineAlg, pi0_combineAlg, hc0]
    · rw [map_mul, pi1_combineAlg, pi1_combineAlg, hc1]
  · apply eq_of_pi0_eq_of_pi1_eq
    · simp only [map_add, map_mul, pi0_combineAlg, hbez0]
    · simp only [map_add, map_mul, pi1_combineAlg, hbez1]

private theorem mem_C_X_dual_ofBlks_rev_v4z3 {a b c q0 q1 q2 : V4Z3 → F2}
    (h0 : pi0 (toAlg a) * pi0 (toAlg q0) + pi0 (toAlg b) * pi0 (toAlg q1) +
      pi0 (toAlg c) * pi0 (toAlg q2) = 0)
    (h1 : pi1 (toAlg a) * pi1 (toAlg q0) + pi1 (toAlg b) * pi1 (toAlg q1) +
      pi1 (toAlg c) * pi1 (toAlg q2) = 0) :
    ofBlks (rev q0) (rev q1) (rev q2) ∈ (groupCode a b c).C_X.dual := by
  have halg : toAlg a * toAlg q0 + toAlg b * toAlg q1 + toAlg c * toAlg q2 = 0 := by
    apply eq_of_pi0_eq_of_pi1_eq
    · simpa [map_add, map_mul, map_zero] using h0
    · simpa [map_add, map_mul, map_zero] using h1
  rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    hX_mulVec_eq_zero_iff]
  simp only [blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two]
  have hrev : rev ((circMatrix a)ᵀ *ᵥ rev q0 + (circMatrix b)ᵀ *ᵥ rev q1 +
      (circMatrix c)ᵀ *ᵥ rev q2) = rev 0 := by
    apply toAlg.injective
    simp only [rev_zero, map_zero, rev_add, rev_circMatrix_transpose_mulVec, rev_rev, map_add,
      toAlg_circMatrix_mulVec, halg]
  rw [← rev_rev ((circMatrix a)ᵀ *ᵥ rev q0 + (circMatrix b)ᵀ *ᵥ rev q1 +
    (circMatrix c)ᵀ *ᵥ rev q2), hrev, rev_rev]

private theorem mem_im_hZ_pi0_of_mem_C_Z {a b c q0 q1 q2 : V4Z3 → F2}
    (hmem : ofBlks (rev q0) (rev q1) (rev q2) ∈ (groupCode a b c).C_Z) :
    ∃ u v w : AddMonoidAlgebra F2 V4,
      pi0 (toAlg q0) = pi0 (toAlg c) * u + pi0 (toAlg b) * w ∧
      pi0 (toAlg q1) = pi0 (toAlg c) * v + pi0 (toAlg a) * w ∧
      pi0 (toAlg q2) = pi0 (toAlg a) * u + pi0 (toAlg b) * v := by
  rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem
  obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
  refine ⟨pi0 (toAlg (rev u)), pi0 (toAlg (rev v)), pi0 (toAlg (rev w)), ?_, ?_, ?_⟩
  · have := congrArg (fun t => pi0 (toAlg (rev t))) h0
    simpa [blk_ofBlks_zero, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec, map_add, map_mul] using this
  · have := congrArg (fun t => pi0 (toAlg (rev t))) h1
    simpa [blk_ofBlks_one, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec, map_add, map_mul] using this
  · have := congrArg (fun t => pi0 (toAlg (rev t))) h2
    simpa [blk_ofBlks_two, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec, map_add, map_mul] using this

private theorem mem_im_hZ_pi1_of_mem_C_Z {a b c q0 q1 q2 : V4Z3 → F2}
    (hmem : ofBlks (rev q0) (rev q1) (rev q2) ∈ (groupCode a b c).C_Z) :
    ∃ u v w : AddMonoidAlgebra F4 V4,
      pi1 (toAlg q0) = pi1 (toAlg c) * u + pi1 (toAlg b) * w ∧
      pi1 (toAlg q1) = pi1 (toAlg c) * v + pi1 (toAlg a) * w ∧
      pi1 (toAlg q2) = pi1 (toAlg a) * u + pi1 (toAlg b) * v := by
  rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem
  obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
  refine ⟨pi1 (toAlg (rev u)), pi1 (toAlg (rev v)), pi1 (toAlg (rev w)), ?_, ?_, ?_⟩
  · have := congrArg (fun t => pi1 (toAlg (rev t))) h0
    simpa [blk_ofBlks_zero, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec, map_add, map_mul] using this
  · have := congrArg (fun t => pi1 (toAlg (rev t))) h1
    simpa [blk_ofBlks_one, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec, map_add, map_mul] using this
  · have := congrArg (fun t => pi1 (toAlg (rev t))) h2
    simpa [blk_ofBlks_two, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec, map_add, map_mul] using this

private theorem zDistance_le_of_witness_v4z3 {a b c q0 q1 q2 : V4Z3 → F2}
    (h0 : pi0 (toAlg a) * pi0 (toAlg q0) + pi0 (toAlg b) * pi0 (toAlg q1) +
      pi0 (toAlg c) * pi0 (toAlg q2) = 0)
    (h1 : pi1 (toAlg a) * pi1 (toAlg q0) + pi1 (toAlg b) * pi1 (toAlg q1) +
      pi1 (toAlg c) * pi1 (toAlg q2) = 0)
    (hnot : ofBlks (rev q0) (rev q1) (rev q2) ∉ (groupCode a b c).C_Z)
    {m : ℕ} (hwt : hammingNorm q0 + hammingNorm q1 + hammingNorm q2 ≤ m) :
    (groupCode a b c).zDistance ≤ (m : ℕ∞) := by
  have hzX := mem_C_X_dual_ofBlks_rev_v4z3 h0 h1
  have hle := CSSCode.zDistance_le hzX hnot
  have hnorm : hammingNorm (ofBlks (rev q0) (rev q1) (rev q2)) =
      hammingNorm q0 + hammingNorm q1 + hammingNorm q2 := by
    rw [hammingNorm_eq_sum_blk, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
      hammingNorm_rev, hammingNorm_rev, hammingNorm_rev]
  rw [hnorm] at hle
  exact hle.trans (by exact_mod_cast hwt)

/-! Block-swap symmetries of `(groupCode a b c).zDistance` and `xDistance`. -/

private def swap01Fin : Fin 3 ≃ Fin 3 where
  toFun | 0 => 1 | 1 => 0 | 2 => 2
  invFun | 0 => 1 | 1 => 0 | 2 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def swap12Fin : Fin 3 ≃ Fin 3 where
  toFun | 0 => 0 | 1 => 2 | 2 => 1
  invFun | 0 => 0 | 1 => 2 | 2 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def swapVec {G : Type*} (σ : Fin 3 ≃ Fin 3) (x : Fin 3 × G → F2) : Fin 3 × G → F2 :=
  fun p => x (σ p.1, p.2)

private theorem hammingNorm_swapVec {G : Type*} [Fintype G]
    (σ : Fin 3 ≃ Fin 3) (x : Fin 3 × G → F2) :
    hammingNorm (swapVec σ x) = hammingNorm x := by
  classical
  rw [hammingNorm, hammingNorm]
  refine Finset.card_bij (fun p _ => (σ p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
  · intro p1 _ p2 _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (σ.injective h1) h2
  · intro q hq
    refine ⟨(σ.symm q.1, q.2), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change x (σ (σ.symm q.1), q.2) ≠ 0
      rw [σ.apply_symm_apply]
      exact (Finset.mem_filter.1 hq).2
    · exact Prod.ext (σ.apply_symm_apply q.1) rfl

private theorem zDistance_swap01 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c : G → F2) :
    (groupCode b a c).zDistance = (groupCode a b c).zDistance := by
  have hle : ∀ x y z : G → F2, (groupCode y x z).zDistance ≤ (groupCode x y z).zDistance := by
    intro x y z
    conv_rhs => rw [CSSCode.zDistance]
    rw [le_iInf_iff]
    rintro ⟨w, hwX, hwnot⟩
    let w' := swapVec swap01Fin w
    have hw'X : w' ∈ (groupCode y x z).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff] at hwX ⊢
      have hb0 : blk w' 0 = blk w 1 := rfl
      have hb1 : blk w' 1 = blk w 0 := rfl
      have hb2 : blk w' 2 = blk w 2 := rfl
      rw [hb0, hb1, hb2, ← hwX]; abel
    have hw'not : w' ∉ (groupCode y x z).C_Z := by
      intro hmem
      apply hwnot
      rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem ⊢
      obtain ⟨u, v, t, h0, h1, h2⟩ := hmem
      refine ⟨v, u, t, ?_, ?_, ?_⟩
      · exact h1
      · exact h0
      · change blk w 2 = _ at h2; simpa [add_comm] using h2
    have h := CSSCode.zDistance_le hw'X hw'not
    rw [hammingNorm_swapVec] at h
    exact h
  exact le_antisymm (hle a b c) (hle b a c)

private theorem zDistance_swap12 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c : G → F2) :
    (groupCode a c b).zDistance = (groupCode a b c).zDistance := by
  have hle : ∀ x y z : G → F2, (groupCode x z y).zDistance ≤ (groupCode x y z).zDistance := by
    intro x y z
    conv_rhs => rw [CSSCode.zDistance]
    rw [le_iInf_iff]
    rintro ⟨w, hwX, hwnot⟩
    let w' := swapVec swap12Fin w
    have hw'X : w' ∈ (groupCode x z y).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff] at hwX ⊢
      have hb0 : blk w' 0 = blk w 0 := rfl
      have hb1 : blk w' 1 = blk w 2 := rfl
      have hb2 : blk w' 2 = blk w 1 := rfl
      rw [hb0, hb1, hb2, ← hwX]; abel
    have hw'not : w' ∉ (groupCode x z y).C_Z := by
      intro hmem
      apply hwnot
      rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem ⊢
      obtain ⟨u, v, t, h0, h1, h2⟩ := hmem
      refine ⟨t, v, u, ?_, ?_, ?_⟩
      · change blk w 0 = _ at h0; simpa [add_comm] using h0
      · change blk w 1 = _ at h2; simpa [add_comm] using h2
      · change blk w 2 = _ at h1; simpa [add_comm] using h1
    have h := CSSCode.zDistance_le hw'X hw'not
    rw [hammingNorm_swapVec] at h
    exact h
  exact le_antisymm (hle a b c) (hle a c b)

private theorem xDistance_swap01 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c : G → F2) :
    (groupCode b a c).xDistance = (groupCode a b c).xDistance := by
  have hle : ∀ x y z : G → F2, (groupCode y x z).xDistance ≤ (groupCode x y z).xDistance := by
    intro x y z
    conv_rhs => rw [CSSCode.xDistance]
    rw [le_iInf_iff]
    rintro ⟨w, hwZ, hwnot⟩
    let w' := swapVec swap01Fin w
    have hw'Z : w' ∈ (groupCode y x z).C_Z.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hZ_mulVec_eq_zero_iff] at hwZ ⊢
      have hb0 : blk w' 0 = blk w 1 := rfl
      have hb1 : blk w' 1 = blk w 0 := rfl
      have hb2 : blk w' 2 = blk w 2 := rfl
      rw [hb0, hb1, hb2]
      exact ⟨hwZ.2.1, hwZ.1, by rw [add_comm]; exact hwZ.2.2⟩
    have hw'not : w' ∉ (groupCode y x z).C_X := by
      intro hmem
      apply hwnot
      rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff] at hmem ⊢
      obtain ⟨μ, h0, h1, h2⟩ := hmem
      exact ⟨μ, h1, h0, h2⟩
    have h := CSSCode.xDistance_le hw'Z hw'not
    rw [hammingNorm_swapVec] at h
    exact h
  exact le_antisymm (hle a b c) (hle b a c)

private theorem xDistance_swap12 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c : G → F2) :
    (groupCode a c b).xDistance = (groupCode a b c).xDistance := by
  have hle : ∀ x y z : G → F2, (groupCode x z y).xDistance ≤ (groupCode x y z).xDistance := by
    intro x y z
    conv_rhs => rw [CSSCode.xDistance]
    rw [le_iInf_iff]
    rintro ⟨w, hwZ, hwnot⟩
    let w' := swapVec swap12Fin w
    have hw'Z : w' ∈ (groupCode x z y).C_Z.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hZ_mulVec_eq_zero_iff] at hwZ ⊢
      have hb0 : blk w' 0 = blk w 0 := rfl
      have hb1 : blk w' 1 = blk w 2 := rfl
      have hb2 : blk w' 2 = blk w 1 := rfl
      rw [hb0, hb1, hb2]
      exact ⟨hwZ.2.2, by rw [add_comm]; exact hwZ.2.1, hwZ.1⟩
    have hw'not : w' ∉ (groupCode x z y).C_X := by
      intro hmem
      apply hwnot
      rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff] at hmem ⊢
      obtain ⟨μ, h0, h1, h2⟩ := hmem
      exact ⟨μ, h0, h2, h1⟩
    have h := CSSCode.xDistance_le hw'Z hw'not
    rw [hammingNorm_swapVec] at h
    exact h
  exact le_antisymm (hle a b c) (hle a c b)

end RingSplitting

/-! ### Part 3: Explicit low-weight lift helpers in `𝔽₂[V₄ × ℤ₃]` -/

section LiftHelpers

private def ptVec (v : V4) (t : ZMod 3) : V4Z3 → F2 :=
  fun p => if p = (v, t) then 1 else 0

private def pairVec (v : V4) (c : F4) : V4Z3 → F2 :=
  match c with
  | .zero => 0
  | .one => fun p => if p = (v, 1) ∨ p = (v, 2) then 1 else 0
  | .w => fun p => if p = (v, 0) ∨ p = (v, 2) then 1 else 0
  | .w2 => fun p => if p = (v, 0) ∨ p = (v, 1) then 1 else 0

private def unitLiftVec (v : V4) (c : F4) : V4Z3 → F2 :=
  match c with
  | .zero => 0
  | .one => ptVec v 0
  | .w => ptVec v 1
  | .w2 => ptVec v 2

private theorem toAlg_ptVec (v : V4) (t : ZMod 3) :
    toAlg (ptVec v t) = AddMonoidAlgebra.single (v, t) 1 := by
  ext p
  rw [coeff_toAlg, coeff_single_apply]
  dsimp only [ptVec]
  by_cases h : p = (v, t)
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem pi0_ptVec (v : V4) (t : ZMod 3) :
    pi0 (toAlg (ptVec v t)) = AddMonoidAlgebra.single v 1 := by
  rw [toAlg_ptVec, pi0_single]

private theorem pi1_ptVec (v : V4) (t : ZMod 3) :
    pi1 (toAlg (ptVec v t)) = AddMonoidAlgebra.single v (omegaPow t) := by
  rw [toAlg_ptVec, pi1_single, show f2ToF4 1 = 1 from rfl, one_mul]

private theorem hammingNorm_ptVec (v : V4) (t : ZMod 3) :
    hammingNorm (ptVec v t) = 1 := by
  rw [hammingNorm]
  have heq : (Finset.univ.filter fun p : V4Z3 => ptVec v t p ≠ 0) = {(v, t)} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_singleton]
    dsimp only [ptVec]
    by_cases h : p = (v, t)
    · subst h; simp
    · simp [h]
  rw [heq, Finset.card_singleton]

private theorem toAlg_pairVec (v : V4) (c : F4) :
    toAlg (pairVec v c) = AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 * f4ToAlg c := by
  have haux : ∀ t1 t2 : ZMod 3, t1 ≠ t2 →
      toAlg (fun p : V4Z3 => if p = (v, t1) ∨ p = (v, t2) then (1 : F2) else 0) =
        AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 *
          (AddMonoidAlgebra.single ((0, 0), t1) 1 + AddMonoidAlgebra.single ((0, 0), t2) 1) := by
    intro t1 t2 hne
    rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    ext ⟨u, t⟩
    rw [coeff_toAlg, coeff_add_apply, coeff_single_apply, coeff_single_apply]
    simp only [Prod.mk_add_mk, v4_add_zero, zero_add, mul_one]
    by_cases h1 : (v, t1) = (u, t)
    · have h2 : (v, t2) ≠ (v, t1) := fun h => hne (congrArg Prod.snd h).symm
      rw [← h1]; simp only [true_or, ↓reduceIte, h2, add_zero]
    · by_cases h2 : (v, t2) = (u, t)
      · have h1' : (v, t1) ≠ (v, t2) := fun h => hne (congrArg Prod.snd h)
        rw [← h2]; simp only [or_true, ↓reduceIte, h1', zero_add]
      · have hnot : ¬((u, t) = (v, t1) ∨ (u, t) = (v, t2)) :=
          fun hc => hc.elim (fun ha => h1 ha.symm) (fun hb => h2 hb.symm)
        simp only [hnot, h1, h2, ↓reduceIte, add_zero]
  cases c <;> dsimp only [pairVec, f4ToAlg]
  · simp [map_zero]
  · exact haux 1 2 (by decide)
  · exact haux 0 2 (by decide)
  · exact haux 0 1 (by decide)

private theorem pi0_pairVec (v : V4) (c : F4) : pi0 (toAlg (pairVec v c)) = 0 := by
  rw [toAlg_pairVec, map_mul, pi0_f4ToAlg, mul_zero]

private theorem pi1_pairVec (v : V4) (c : F4) :
    pi1 (toAlg (pairVec v c)) = AddMonoidAlgebra.single v c := by
  rw [toAlg_pairVec, map_mul, pi1_single, pi1_f4ToAlg, AddMonoidAlgebra.single_mul_single,
    v4_add_zero, show f2ToF4 1 = 1 from rfl, omegaPow_zero, mul_one, one_mul]

private theorem hammingNorm_pairVec_le (v : V4) (c : F4) :
    hammingNorm (pairVec v c) ≤ if c = 0 then 0 else 2 := by
  have h2 : ∀ t1 t2 : ZMod 3,
      hammingNorm (fun p : V4Z3 => if p = (v, t1) ∨ p = (v, t2) then (1 : F2) else 0) ≤ 2 := by
    intro t1 t2
    rw [hammingNorm]
    have hsub : (Finset.univ.filter fun p : V4Z3 =>
        (if p = (v, t1) ∨ p = (v, t2) then (1 : F2) else 0) ≠ 0) ⊆ {(v, t1), (v, t2)} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hp ⊢
      by_contra h
      push Not at h
      have hnot : ¬(p = (v, t1) ∨ p = (v, t2)) :=
        fun hc => hc.elim (fun ha => h.1 ha) (fun hb => h.2 hb)
      simp only [hnot, ↓reduceIte] at hp
      exact hp rfl
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  cases c
  · simp [pairVec, hammingNorm, show F4.zero = (0 : F4) from rfl]
  · dsimp only [pairVec]; simp only [show F4.one ≠ (0 : F4) by decide, ↓reduceIte]; exact h2 1 2
  · dsimp only [pairVec]; simp only [show F4.w ≠ (0 : F4) by decide, ↓reduceIte]; exact h2 0 2
  · dsimp only [pairVec]; simp only [show F4.w2 ≠ (0 : F4) by decide, ↓reduceIte]; exact h2 0 1

private theorem pi0_unitLiftVec (v : V4) (c : F4) :
    pi0 (toAlg (unitLiftVec v c)) = if c = 0 then 0 else AddMonoidAlgebra.single v 1 := by
  cases c
  · simp [unitLiftVec, show F4.zero = (0 : F4) from rfl]
  · simp [unitLiftVec, pi0_ptVec, show F4.one ≠ (0 : F4) by decide]
  · simp [unitLiftVec, pi0_ptVec, show F4.w ≠ (0 : F4) by decide]
  · simp [unitLiftVec, pi0_ptVec, show F4.w2 ≠ (0 : F4) by decide]

private theorem pi1_unitLiftVec (v : V4) (c : F4) :
    pi1 (toAlg (unitLiftVec v c)) = AddMonoidAlgebra.single v c := by
  cases c
  · simp [unitLiftVec, show F4.zero = (0 : F4) from rfl]
  · simp [unitLiftVec, pi1_ptVec, omegaPow]
  · simp [unitLiftVec, pi1_ptVec, omegaPow]
  · simp [unitLiftVec, pi1_ptVec, omegaPow]

private theorem hammingNorm_unitLiftVec_le (v : V4) (c : F4) :
    hammingNorm (unitLiftVec v c) ≤ if c = 0 then 0 else 1 := by
  cases c
  · simp [unitLiftVec, hammingNorm, show F4.zero = (0 : F4) from rfl]
  · simp only [unitLiftVec, hammingNorm_ptVec, show F4.one ≠ (0 : F4) by decide, ↓reduceIte, le_rfl]
  · simp only [unitLiftVec, hammingNorm_ptVec, show F4.w ≠ (0 : F4) by decide, ↓reduceIte, le_rfl]
  · simp only [unitLiftVec, hammingNorm_ptVec, show F4.w2 ≠ (0 : F4) by decide, ↓reduceIte, le_rfl]

private theorem hammingNorm_add_le_t12 {α : Type*} [Fintype α] (f g : α → F2) :
    hammingNorm (f + g) ≤ hammingNorm f + hammingNorm g := by
  classical
  rw [hammingNorm, hammingNorm, hammingNorm]
  calc (Finset.univ.filter fun x => (f + g) x ≠ 0).card
      ≤ ((Finset.univ.filter fun x => f x ≠ 0) ∪ (Finset.univ.filter fun x => g x ≠ 0)).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
          Finset.mem_union] at hx ⊢
        by_contra h
        push Not at h
        rw [h.1, h.2, add_zero] at hx
        exact hx rfl
    _ ≤ _ := Finset.card_union_le _ _

private theorem exists_lift_m1_ann_wt3 {a0 : AddMonoidAlgebra F2 V4} (ha0 : augV4 a0 = 0)
    {r1 r1' : AddMonoidAlgebra F4 V4} (hr1 : augV4 r1 = 0) (hr1'_aug : augV4 r1' = 0)
    (hr1'_coord : coordV4 r1' = coordV4 r1) (hc00 : r1'.coeff (0, 0) = 0)
    (hnz : r1'.coeff (1, 0) ≠ 0 ∧ r1'.coeff (0, 1) ≠ 0 ∧ r1'.coeff (1, 1) ≠ 0) :
    ∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧
      a0 * pi0 (toAlg q) = 0 ∧ r1 * pi1 (toAlg q) = 0 ∧
      coordV4 (pi1 (toAlg q)) = coordV4 r1 := by
  let qA : V4Z3 → F2 :=
    pairVec (1, 1) (r1'.coeff (1, 1)) +
    unitLiftVec (1, 0) (r1'.coeff (1, 0)) + unitLiftVec (0, 1) (r1'.coeff (0, 1))
  let qB : V4Z3 → F2 :=
    pairVec (0, 1) (r1'.coeff (0, 1)) +
    unitLiftVec (1, 0) (r1'.coeff (1, 0)) + unitLiftVec (1, 1) (r1'.coeff (1, 1))
  let qC : V4Z3 → F2 :=
    pairVec (1, 0) (r1'.coeff (1, 0)) +
    unitLiftVec (0, 1) (r1'.coeff (0, 1)) + unitLiftVec (1, 1) (r1'.coeff (1, 1))
  have hpi1_eq : ∀ q : V4Z3 → F2,
      pi1 (toAlg q) = AddMonoidAlgebra.single (1, 0) (r1'.coeff (1, 0)) +
        AddMonoidAlgebra.single (0, 1) (r1'.coeff (0, 1)) +
        AddMonoidAlgebra.single (1, 1) (r1'.coeff (1, 1)) →
      pi1 (toAlg q) = r1' := fun q hq => by
    rw [hq]; ext v; simp only [coeff_add_apply, coeff_single_apply]
    rcases v4_cases v with rfl | rfl | rfl | rfl <;>
      simp [hc00, show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
        show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
        show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]
  have hqA_pi1 : pi1 (toAlg qA) = r1' := hpi1_eq qA (by
    simp only [qA, map_add, pi1_pairVec, pi1_unitLiftVec]; abel)
  have hqB_pi1 : pi1 (toAlg qB) = r1' := hpi1_eq qB (by
    simp only [qB, map_add, pi1_pairVec, pi1_unitLiftVec]; abel)
  have hqC_pi1 : pi1 (toAlg qC) = r1' := hpi1_eq qC (by
    simp only [qC, map_add, pi1_pairVec, pi1_unitLiftVec])
  have hqA_pi0 : pi0 (toAlg qA) =
      AddMonoidAlgebra.single (1, 0) 1 + AddMonoidAlgebra.single (0, 1) 1 := by
    simp only [qA, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.1, hnz.2.1, ↓reduceIte, zero_add]
  have hqB_pi0 : pi0 (toAlg qB) =
      AddMonoidAlgebra.single (1, 0) 1 + AddMonoidAlgebra.single (1, 1) 1 := by
    simp only [qB, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.1, hnz.2.2, ↓reduceIte, zero_add]
  have hqC_pi0 : pi0 (toAlg qC) =
      AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1 := by
    simp only [qC, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.2.1, hnz.2.2, ↓reduceIte, zero_add]
  have hqA_wt : hammingNorm qA ≤ 4 := by
    have h1 := hammingNorm_add_le_t12 (pairVec (1, 1) (r1'.coeff (1, 1)) +
      unitLiftVec (1, 0) (r1'.coeff (1, 0))) (unitLiftVec (0, 1) (r1'.coeff (0, 1)))
    have h2 := hammingNorm_add_le_t12 (pairVec (1, 1) (r1'.coeff (1, 1)))
      (unitLiftVec (1, 0) (r1'.coeff (1, 0)))
    have n1 := hammingNorm_pairVec_le (1, 1) (r1'.coeff (1, 1))
    have n2 := hammingNorm_unitLiftVec_le (1, 0) (r1'.coeff (1, 0))
    have n3 := hammingNorm_unitLiftVec_le (0, 1) (r1'.coeff (0, 1))
    dsimp only [qA]; split_ifs at n1 n2 n3 <;> omega
  have hqB_wt : hammingNorm qB ≤ 4 := by
    have h1 := hammingNorm_add_le_t12 (pairVec (0, 1) (r1'.coeff (0, 1)) +
      unitLiftVec (1, 0) (r1'.coeff (1, 0))) (unitLiftVec (1, 1) (r1'.coeff (1, 1)))
    have h2 := hammingNorm_add_le_t12 (pairVec (0, 1) (r1'.coeff (0, 1)))
      (unitLiftVec (1, 0) (r1'.coeff (1, 0)))
    have n1 := hammingNorm_pairVec_le (0, 1) (r1'.coeff (0, 1))
    have n2 := hammingNorm_unitLiftVec_le (1, 0) (r1'.coeff (1, 0))
    have n3 := hammingNorm_unitLiftVec_le (1, 1) (r1'.coeff (1, 1))
    dsimp only [qB]; split_ifs at n1 n2 n3 <;> omega
  have hqC_wt : hammingNorm qC ≤ 4 := by
    have h1 := hammingNorm_add_le_t12 (pairVec (1, 0) (r1'.coeff (1, 0)) +
      unitLiftVec (0, 1) (r1'.coeff (0, 1))) (unitLiftVec (1, 1) (r1'.coeff (1, 1)))
    have h2 := hammingNorm_add_le_t12 (pairVec (1, 0) (r1'.coeff (1, 0)))
      (unitLiftVec (0, 1) (r1'.coeff (0, 1)))
    have n1 := hammingNorm_pairVec_le (1, 0) (r1'.coeff (1, 0))
    have n2 := hammingNorm_unitLiftVec_le (0, 1) (r1'.coeff (0, 1))
    have n3 := hammingNorm_unitLiftVec_le (1, 1) (r1'.coeff (1, 1))
    dsimp only [qC]; split_ifs at n1 n2 n3 <;> omega
  have hr1_mul : r1 * r1' = 0 := by
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hr1 hr1'_aug, hr1'_coord,
      det2_self two_eq_zero_f4, zero_smul]
  rcases f2_cases_t12 (coordV4 a0).1 with h1 | h1 <;>
  rcases f2_cases_t12 (coordV4 a0).2 with h2 | h2
  · refine ⟨qA, hqA_wt, ?_, by rw [hqA_pi1, hr1_mul], by rw [hqA_pi1, hr1'_coord]⟩
    have haugA : augV4 (pi0 (toAlg qA)) = 0 := by
      rw [hqA_pi0, augV4_add, augV4_single, augV4_single]; decide
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 ha0 haugA, det2, h1, h2]
    simp
  · refine ⟨qB, hqB_wt, ?_, by rw [hqB_pi1, hr1_mul], by rw [hqB_pi1, hr1'_coord]⟩
    have haugB : augV4 (pi0 (toAlg qB)) = 0 := by
      rw [hqB_pi0, augV4_add, augV4_single, augV4_single]; decide
    have hcB : coordV4 (pi0 (toAlg qB)) = (0, 1) := by
      rw [hqB_pi0, coordV4_add, coordV4_single_10, coordV4_single_11]
      ext <;> decide
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 ha0 haugB, hcB, det2, h1, h2]
    simp
  · refine ⟨qC, hqC_wt, ?_, by rw [hqC_pi1, hr1_mul], by rw [hqC_pi1, hr1'_coord]⟩
    have haugC : augV4 (pi0 (toAlg qC)) = 0 := by
      rw [hqC_pi0, augV4_add, augV4_single, augV4_single]; decide
    have hcC : coordV4 (pi0 (toAlg qC)) = (1, 0) := by
      rw [hqC_pi0, coordV4_add, coordV4_single_01, coordV4_single_11]
      ext <;> decide
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 ha0 haugC, hcC, det2, h1, h2]
    simp
  · refine ⟨qA, hqA_wt, ?_, by rw [hqA_pi1, hr1_mul], by rw [hqA_pi1, hr1'_coord]⟩
    have haugA : augV4 (pi0 (toAlg qA)) = 0 := by
      rw [hqA_pi0, augV4_add, augV4_single, augV4_single]; decide
    have hcA : coordV4 (pi0 (toAlg qA)) = (1, 1) := by
      rw [hqA_pi0, coordV4_add, coordV4_single_10, coordV4_single_01]
      ext <;> decide
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 ha0 haugA, hcA, det2, h1, h2]
    simp [show (1 : F2) + 1 = 0 by decide]

/-- Key lift lemma for Theorem A (Subcases A1/A2): for any `r1 ∈ m₁ \ (𝔽₄ • J₁)` and any
`a0 ∈ m₀`, there exists `q : V4Z3 → F2` of weight `≤ 4` such that `a0 * pi0 q = 0`,
`r1 * pi1 q = 0`, and `coordV4 (pi1 q) = coordV4 r1`. -/
private theorem exists_lift_m1_ann {a0 : AddMonoidAlgebra F2 V4} (ha0 : augV4 a0 = 0)
    {r1 : AddMonoidAlgebra F4 V4} (hr1 : augV4 r1 = 0) :
    ∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧
      a0 * pi0 (toAlg q) = 0 ∧ r1 * pi1 (toAlg q) = 0 ∧
      coordV4 (pi1 (toAlg q)) = coordV4 r1 := by
  let c0 := r1.coeff (0, 0)
  let r1' : AddMonoidAlgebra F4 V4 := r1 + c0 • socleV4 F4
  have hr1'_aug : augV4 r1' = 0 := by
    dsimp only [r1']
    rw [augV4_add, hr1, zero_add]
    dsimp only [augV4]
    simp only [coeff_smul_apply, coeff_socleV4, mul_one]
    calc c0 + c0 + c0 + c0 = (c0 + c0) + (c0 + c0) := by ring
      _ = 0 := by rw [add_self_k two_eq_zero_f4]
  have hr1'_coord : coordV4 r1' = coordV4 r1 := by
    dsimp only [r1']
    rw [coordV4_add, coordV4_smul, coordV4_socleV4 two_eq_zero_f4]
    ext <;> simp
  have hc00 : r1'.coeff (0, 0) = 0 := by
    dsimp only [r1']
    rw [coeff_add_apply, coeff_smul_apply, coeff_socleV4, mul_one, add_self_k two_eq_zero_f4]
  have hwt_count : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card ≤ 2 ∨
      (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card = 3 := by
    have hsub : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0) ⊆
        Finset.univ.erase ((0 : ZMod 2), (0 : ZMod 2)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
      refine ⟨fun h => hv (h ▸ hc00), trivial⟩
    have hle3 : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card ≤ 3 := by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
      have hv4 : Fintype.card V4 = 4 := by decide
      omega
    omega
  rcases hwt_count with hle2 | heq3
  · let q : V4Z3 → F2 :=
      pairVec (0, 0) (r1'.coeff (0, 0)) + pairVec (1, 0) (r1'.coeff (1, 0)) +
      pairVec (0, 1) (r1'.coeff (0, 1)) + pairVec (1, 1) (r1'.coeff (1, 1))
    have hpi0 : pi0 (toAlg q) = 0 := by
      simp only [q, map_add, pi0_pairVec, add_zero]
    have hpi1 : pi1 (toAlg q) = r1' := by
      simp only [q, map_add, pi1_pairVec]
      ext v
      simp only [coeff_add_apply, coeff_single_apply]
      rcases v4_cases v with rfl | rfl | rfl | rfl <;>
        simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
          show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
          show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
          show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
          show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
          show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
          show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
          show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
          show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide,
          show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
          show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
          show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]
    have hwt : hammingNorm q ≤ 4 := by
      have hle : hammingNorm q ≤
          (if r1'.coeff (0, 0) = 0 then 0 else 2) +
          (if r1'.coeff (1, 0) = 0 then 0 else 2) +
          (if r1'.coeff (0, 1) = 0 then 0 else 2) +
          (if r1'.coeff (1, 1) = 0 then 0 else 2) := by
        have h1 := hammingNorm_add_le_t12 (pairVec (0, 0) (r1'.coeff (0, 0)) +
            pairVec (1, 0) (r1'.coeff (1, 0)) + pairVec (0, 1) (r1'.coeff (0, 1)))
            (pairVec (1, 1) (r1'.coeff (1, 1)))
        have h2 := hammingNorm_add_le_t12 (pairVec (0, 0) (r1'.coeff (0, 0)) +
            pairVec (1, 0) (r1'.coeff (1, 0))) (pairVec (0, 1) (r1'.coeff (0, 1)))
        have h3 := hammingNorm_add_le_t12 (pairVec (0, 0) (r1'.coeff (0, 0)))
            (pairVec (1, 0) (r1'.coeff (1, 0)))
        have n0 := hammingNorm_pairVec_le (0, 0) (r1'.coeff (0, 0))
        have n1 := hammingNorm_pairVec_le (1, 0) (r1'.coeff (1, 0))
        have n2 := hammingNorm_pairVec_le (0, 1) (r1'.coeff (0, 1))
        have n3 := hammingNorm_pairVec_le (1, 1) (r1'.coeff (1, 1))
        dsimp only [q]; omega
      have hcard : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card =
          (if r1'.coeff (0, 0) = 0 then 0 else 1) +
          (if r1'.coeff (1, 0) = 0 then 0 else 1) +
          (if r1'.coeff (0, 1) = 0 then 0 else 1) +
          (if r1'.coeff (1, 1) = 0 then 0 else 1) := by
        rw [Finset.card_filter, sum_v4]
        simp only [ne_eq, ite_not]
      have h2sum : (if r1'.coeff (0, 0) = 0 then 0 else 2) +
          (if r1'.coeff (1, 0) = 0 then 0 else 2) +
          (if r1'.coeff (0, 1) = 0 then 0 else 2) +
          (if r1'.coeff (1, 1) = 0 then 0 else 2) =
          2 * (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card := by
        rw [hcard]
        split_ifs <;> omega
      omega
    refine ⟨q, hwt, by rw [hpi0, mul_zero], ?_, by rw [hpi1, hr1'_coord]⟩
    rw [hpi1, mul_eq_det_smul_socleV4 two_eq_zero_f4 hr1 hr1'_aug, hr1'_coord,
      det2_self two_eq_zero_f4, zero_smul]
  · have hnz : r1'.coeff (1, 0) ≠ 0 ∧ r1'.coeff (0, 1) ≠ 0 ∧ r1'.coeff (1, 1) ≠ 0 := by
      have hcard : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card =
          (if r1'.coeff (0, 0) = 0 then 0 else 1) +
          (if r1'.coeff (1, 0) = 0 then 0 else 1) +
          (if r1'.coeff (0, 1) = 0 then 0 else 1) +
          (if r1'.coeff (1, 1) = 0 then 0 else 1) := by
        rw [Finset.card_filter, sum_v4]; simp only [ne_eq, ite_not]
      rw [heq3] at hcard
      simp only [hc00, ↓reduceIte] at hcard
      refine ⟨?_, ?_, ?_⟩ <;>
        (intro h; simp only [h, ↓reduceIte] at hcard; split_ifs at hcard <;> omega)
    exact exists_lift_m1_ann_wt3 ha0 hr1 hr1'_aug hr1'_coord hc00 hnz

end LiftHelpers

/-! ### Part 4: Theorem A (`¬ IsPrincipalTriple (pi1 a) (pi1 b) (pi1 c) ⇒ d_Z ≤ 4`) -/

section TheoremA

private theorem add_self_alg_f2_v4 (r : AddMonoidAlgebra F2 V4) : r + r = 0 := by
  ext v; rw [coeff_add_apply, AddMonoidAlgebra.coeff_zero]; exact F2.add_self _

private theorem unit_mul_s10_v4 {u : AddMonoidAlgebra F2 V4} (hu : augV4 u ≠ 0) :
    u * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) =
      (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) ∨
    u * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) =
      (AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1) := by
  have hu1 : augV4 u = 1 := (f2_cases_t12 (augV4 u)).resolve_left hu
  have hmul_coeff : ∀ v : V4,
      (u * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1)).coeff v =
        u.coeff v + u.coeff (v + (1, 0)) := fun v => by
    rw [coeff_mul_v4, sum_v4]
    simp only [coeff_add_apply, coeff_single_apply]
    rcases v4_cases v with rfl | rfl | rfl | rfl
    · simp only [show ((0 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (0, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (0, 1) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (1, 1) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        ↓reduceIte, add_zero, zero_add, mul_one, mul_zero]
    · simp only [show ((1 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (1, 0) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, add_comm]
    · simp only [show ((0 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (0, 1) by decide,
        show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide,
        show ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) by decide,
        show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        ↓reduceIte, add_zero, zero_add, mul_one, mul_zero]
    · simp only [show ((1 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (1, 1) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, add_comm]
  rcases f2_cases_t12 (u.coeff (0, 0) + u.coeff (1, 0)) with hsum | hsum
  · right
    have hsum2 : u.coeff (0, 1) + u.coeff (1, 1) = 1 := by
      have := hu1; dsimp only [augV4] at this
      rw [hsum, zero_add] at this; exact this
    ext v
    rw [hmul_coeff, coeff_add_apply, coeff_single_apply, coeff_single_apply]
    rcases v4_cases v with rfl | rfl | rfl | rfl
    · rw [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide, hsum]
      simp [show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide]
    · rw [show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) by decide, add_comm, hsum]
      simp [show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
        show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide]
    · rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide, hsum2]
      simp [show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]
    · rw [show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) by decide, add_comm, hsum2]
      simp [show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide]
  · left
    have hsum2 : u.coeff (0, 1) + u.coeff (1, 1) = 0 := by
      have := hu1; dsimp only [augV4] at this
      rw [hsum] at this
      rcases f2_cases_t12 (u.coeff (0, 1) + u.coeff (1, 1)) with h | h
      · exact h
      · rw [add_assoc, h] at this; exact absurd this (by decide)
    ext v
    rw [hmul_coeff, coeff_add_apply, coeff_single_apply, coeff_single_apply]
    rcases v4_cases v with rfl | rfl | rfl | rfl
    · rw [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide, hsum]
      simp [show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide]
    · rw [show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) by decide, add_comm, hsum]
      simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide]
    · rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide, hsum2]
      simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide]
    · rw [show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) by decide, add_comm, hsum2]
      simp [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
        show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide]

private theorem zDistance_le_four_of_det_pi1_ab_units_pi0 {a b c : V4Z3 → F2}
    (ha1 : augV4 (pi1 (toAlg a)) = 0) (hb1 : augV4 (pi1 (toAlg b)) = 0)
    (hc1 : augV4 (pi1 (toAlg c)) = 0)
    (hdet : det2 (coordV4 (pi1 (toAlg a))) (coordV4 (pi1 (toAlg b))) ≠ 0)
    (ha0 : augV4 (pi0 (toAlg a)) ≠ 0) (hb0 : augV4 (pi0 (toAlg b)) ≠ 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hca1 : coordV4 (pi1 (toAlg a)) ≠ (0, 0) := fun h => by
    rw [h, det2, zero_mul, zero_mul, add_zero] at hdet; exact hdet rfl
  have hcb1 : coordV4 (pi1 (toAlg b)) ≠ (0, 0) := fun h => by
    rw [h, det2, mul_zero, mul_zero, add_zero] at hdet; exact hdet rfl
  let s0 : V4Z3 → F2 := ptVec (0, 0) 0 + ptVec (1, 0) 0
  have hs0_pi1 : pi1 (toAlg s0) =
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1 := by
    simp [s0, map_add, pi1_ptVec, omegaPow]; rfl
  have hs0_aug1 : augV4 (pi1 (toAlg s0)) = 0 := by
    rw [hs0_pi1, augV4_add, augV4_single, augV4_single]; decide
  have hs0_coord1 : coordV4 (pi1 (toAlg s0)) = (1, 0) := by
    rw [hs0_pi1, coordV4_add, coordV4_single_00, coordV4_single_10]; ext <;> simp
  by_cases hda : det2 (coordV4 (pi1 (toAlg a))) (1, 0) = 0
  · let q : V4Z3 → F2 := pairVec (0, 0) 1 + pairVec (1, 0) 1
    have hq_pi0 : pi0 (toAlg q) = 0 := by simp [q, map_add, pi0_pairVec]
    have hq_pi1 : pi1 (toAlg q) = pi1 (toAlg s0) := by
      simp [q, map_add, pi1_pairVec, hs0_pi1]
    have hq_wt : hammingNorm q ≤ 4 := by
      have h := hammingNorm_add_le_t12 (pairVec (0, 0) 1) (pairVec (1, 0) 1)
      have n1 := hammingNorm_pairVec_le (0, 0) 1
      have n2 := hammingNorm_pairVec_le (1, 0) 1
      simp only [show (1 : F4) ≠ 0 by decide, ↓reduceIte] at n1 n2
      dsimp only [q]; omega
    refine zDistance_le_of_witness_v4z3 (q0 := q) (q1 := 0) (q2 := 0)
      (by simp [hq_pi0]) ?_ (fun hmem => ?_) (by simpa [hammingNorm] using hq_wt)
    · simp only [map_zero, mul_zero, add_zero, hq_pi1]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 ha1 hs0_aug1, hs0_coord1, hda, zero_smul]
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
      simp only [map_zero] at h1 h2
      obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f4
        (fun _ _ => f4_mul_eq_zero) ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
      rw [coordV4_zero] at hl1
      have hl : l = 0 := by
        by_contra hl0'
        apply hca1
        ext
        · exact (f4_mul_eq_zero (congrArg Prod.fst hl1).symm).resolve_left hl0'
        · exact (f4_mul_eq_zero (congrArg Prod.snd hl1).symm).resolve_left hl0'
      rw [hl, zero_mul, zero_mul, hq_pi1, hs0_coord1] at hl0
      exact (by decide : (1 : F4) ≠ 0) (congrArg Prod.fst hl0)
  · by_cases hdb : det2 (coordV4 (pi1 (toAlg b))) (1, 0) = 0
    · let q : V4Z3 → F2 := pairVec (0, 0) 1 + pairVec (1, 0) 1
      have hq_pi0 : pi0 (toAlg q) = 0 := by simp [q, map_add, pi0_pairVec]
      have hq_pi1 : pi1 (toAlg q) = pi1 (toAlg s0) := by
        simp [q, map_add, pi1_pairVec, hs0_pi1]
      have hq_wt : hammingNorm q ≤ 4 := by
        have h := hammingNorm_add_le_t12 (pairVec (0, 0) 1) (pairVec (1, 0) 1)
        have n1 := hammingNorm_pairVec_le (0, 0) 1
        have n2 := hammingNorm_pairVec_le (1, 0) 1
        simp only [show (1 : F4) ≠ 0 by decide, ↓reduceIte] at n1 n2
        dsimp only [q]; omega
      refine zDistance_le_of_witness_v4z3 (q0 := 0) (q1 := q) (q2 := 0)
        (by simp [hq_pi0]) ?_ (fun hmem => ?_) (by simpa [hammingNorm] using hq_wt)
      · simp only [map_zero, mul_zero, zero_add, add_zero, hq_pi1]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1 hs0_aug1, hs0_coord1, hdb, zero_smul]
      · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
        simp only [map_zero] at h0 h2
        obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f4
          (fun _ _ => f4_mul_eq_zero) ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
        rw [coordV4_zero] at hl0
        have hl : l = 0 := by
          by_contra hl0'
          apply hcb1
          ext
          · exact (f4_mul_eq_zero (congrArg Prod.fst hl0).symm).resolve_left hl0'
          · exact (f4_mul_eq_zero (congrArg Prod.snd hl0).symm).resolve_left hl0'
        rw [hl, zero_mul, zero_mul, hq_pi1, hs0_coord1] at hl1
        exact (by decide : (1 : F4) ≠ 0) (congrArg Prod.fst hl1)
    · obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hda hdb
      have hex_sh : ∃ sh : V4, (sh = (0, 0) ∨ sh = (0, 1)) ∧
          pi0 (toAlg a) * (AddMonoidAlgebra.single (0, 0) 1 +
              AddMonoidAlgebra.single (1, 0) 1) +
            pi0 (toAlg b) * (AddMonoidAlgebra.single sh 1 +
              AddMonoidAlgebra.single (sh + (1, 0)) 1) = 0 := by
        have hsh_mul : ∀ u : AddMonoidAlgebra F2 V4,
            u * (AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1) =
              AddMonoidAlgebra.single (0, 1) 1 *
                (u * (AddMonoidAlgebra.single (0, 0) 1 +
                  AddMonoidAlgebra.single (1, 0) 1)) := by
          intro u
          have hfac : AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) (1 : F2) +
                AddMonoidAlgebra.single (1, 1) 1 =
              AddMonoidAlgebra.single (0, 1) 1 *
                (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) := by
            rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
            simp [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide]
          rw [hfac]; ring
        have hflip1 : AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) (1 : F2) *
            (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) =
            AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1 := by
          rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
          simp [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide]
        have hflip2 : AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) (1 : F2) *
            (AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1) =
            AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1 := by
          rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
          simp [show ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) by decide,
            show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) by decide]
        rcases unit_mul_s10_v4 ha0 with ha_e | ha_e <;>
        rcases unit_mul_s10_v4 hb0 with hb_e | hb_e
        · refine ⟨(0, 0), Or.inl rfl, ?_⟩
          rw [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide, ha_e, hb_e]
          exact add_self_alg_f2_v4 _
        · refine ⟨(0, 1), Or.inr rfl, ?_⟩
          rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide, hsh_mul,
            ha_e, hb_e, hflip2]
          exact add_self_alg_f2_v4 _
        · refine ⟨(0, 1), Or.inr rfl, ?_⟩
          rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide, hsh_mul,
            ha_e, hb_e, hflip1]
          exact add_self_alg_f2_v4 _
        · refine ⟨(0, 0), Or.inl rfl, ?_⟩
          rw [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide, ha_e, hb_e]
          exact add_self_alg_f2_v4 _
      obtain ⟨sh, hsh, hpi0_sum⟩ := hex_sh
      let q1 : V4Z3 → F2 := ptVec sh k + ptVec (sh + (1, 0)) k
      have hs0_pi0 : pi0 (toAlg s0) =
          AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1 := by
        simp [s0, map_add, pi0_ptVec]
      have hq1_pi0 : pi0 (toAlg q1) =
          AddMonoidAlgebra.single sh 1 + AddMonoidAlgebra.single (sh + (1, 0)) 1 := by
        simp [q1, map_add, pi0_ptVec]
      have hq1_pi1 : pi1 (toAlg q1) =
          AddMonoidAlgebra.single sh (omegaPow k) +
          AddMonoidAlgebra.single (sh + (1, 0)) (omegaPow k) := by
        simp [q1, map_add, pi1_ptVec]
      have hq1_aug1 : augV4 (pi1 (toAlg q1)) = 0 := by
        rw [hq1_pi1, augV4_add, augV4_single, augV4_single, add_self_k two_eq_zero_f4]
      have hq1_coord1 : coordV4 (pi1 (toAlg q1)) = (omegaPow k, 0) := by
        rw [hq1_pi1]
        rcases hsh with rfl | rfl
        · rw [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide,
            coordV4_add, coordV4_single_00, coordV4_single_10]; ext <;> simp
        · rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide,
            coordV4_add, coordV4_single_01, coordV4_single_11]
          ext
          · simp
          · exact add_self_k two_eq_zero_f4 _
      have hwt : hammingNorm s0 + hammingNorm q1 + hammingNorm (0 : V4Z3 → F2) ≤ 4 := by
        have n0 := hammingNorm_add_le_t12 (ptVec (0, 0) 0) (ptVec (1, 0) 0)
        have n1 := hammingNorm_add_le_t12 (ptVec sh k) (ptVec (sh + (1, 0)) k)
        rw [hammingNorm_ptVec, hammingNorm_ptVec] at n0 n1
        have n2 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        dsimp only [s0, q1]; omega
      refine zDistance_le_of_witness_v4z3 (q0 := s0) (q1 := q1) (q2 := 0)
        (by simp only [map_zero, mul_zero, add_zero, hs0_pi0, hq1_pi0]; exact hpi0_sum)
        ?_ (fun hmem => ?_) hwt
      · simp only [map_zero, mul_zero, add_zero]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 ha1 hs0_aug1,
          mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1 hq1_aug1,
          hs0_coord1, hq1_coord1, ← add_smul]
        have hdet_q1 : det2 (coordV4 (pi1 (toAlg b))) (omegaPow k, 0) =
            det2 (coordV4 (pi1 (toAlg b))) (1, 0) * omegaPow k := by
          dsimp only [det2]; ring
        rw [hdet_q1, hk, zero_smul]
      · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
        simp only [map_zero] at h2
        obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f4
          (fun _ _ => f4_mul_eq_zero) ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
        rw [hs0_coord1] at hl0
        rw [hq1_coord1] at hl1
        have hdet_eq : det2 (1, 0) (omegaPow k, 0) =
            l * l * det2 (coordV4 (pi1 (toAlg b))) (coordV4 (pi1 (toAlg a))) := by
          rw [hl0, hl1]; dsimp only [det2]; ring
        have hdet_lhs : det2 ((1 : F4), 0) (omegaPow k, 0) = 0 := by dsimp only [det2]; ring
        rw [hdet_lhs, det2_comm] at hdet_eq
        have hl0' : l = 0 := by
          rcases f4_mul_eq_zero hdet_eq.symm with hll | hd
          · rcases f4_mul_eq_zero hll with rfl | rfl <;> rfl
          · exact absurd hd hdet
        rw [hl0', zero_mul, zero_mul] at hl0
        exact (by decide : (1 : F4) ≠ 0) (congrArg Prod.fst hl0)

private theorem zDistance_le_four_of_det_pi1_ab {a b c : V4Z3 → F2}
    (ha1 : augV4 (pi1 (toAlg a)) = 0) (hb1 : augV4 (pi1 (toAlg b)) = 0)
    (hc1 : augV4 (pi1 (toAlg c)) = 0)
    (hdet : det2 (coordV4 (pi1 (toAlg a))) (coordV4 (pi1 (toAlg b))) ≠ 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hca1 : coordV4 (pi1 (toAlg a)) ≠ (0, 0) := fun h => by
    rw [h, det2, zero_mul, zero_mul, add_zero] at hdet; exact hdet rfl
  have hcb1 : coordV4 (pi1 (toAlg b)) ≠ (0, 0) := fun h => by
    rw [h, det2, mul_zero, mul_zero, add_zero] at hdet; exact hdet rfl
  by_cases ha0 : augV4 (pi0 (toAlg a)) = 0
  · obtain ⟨q, hwt, hq0, hq1, hcq1⟩ := exists_lift_m1_ann ha0 ha1
    refine zDistance_le_of_witness_v4z3 (q0 := q) (q1 := 0) (q2 := 0)
      (by simp [hq0]) (by simp [hq1]) (fun hmem => ?_) (by simpa [hammingNorm] using hwt)
    obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
    simp only [map_zero] at h1 h2
    obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f4 (fun _ _ => f4_mul_eq_zero)
      ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
    rw [coordV4_zero] at hl1
    have hl : l = 0 := by
      by_contra hl0'
      apply hca1
      ext
      · exact (f4_mul_eq_zero (congrArg Prod.fst hl1).symm).resolve_left hl0'
      · exact (f4_mul_eq_zero (congrArg Prod.snd hl1).symm).resolve_left hl0'
    rw [hl, zero_mul, zero_mul] at hl0
    rw [hcq1] at hl0
    exact hca1 hl0
  · by_cases hb0 : augV4 (pi0 (toAlg b)) = 0
    · obtain ⟨q, hwt, hq0, hq1, hcq1⟩ := exists_lift_m1_ann hb0 hb1
      refine zDistance_le_of_witness_v4z3 (q0 := 0) (q1 := q) (q2 := 0)
        (by simp [hq0]) (by simp [hq1]) (fun hmem => ?_) (by simpa [hammingNorm] using hwt)
      obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
      simp only [map_zero] at h0 h2
      obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f4
        (fun _ _ => f4_mul_eq_zero) ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
      rw [coordV4_zero] at hl0
      have hl : l = 0 := by
        by_contra hl0'
        apply hcb1
        ext
        · exact (f4_mul_eq_zero (congrArg Prod.fst hl0).symm).resolve_left hl0'
        · exact (f4_mul_eq_zero (congrArg Prod.snd hl0).symm).resolve_left hl0'
      rw [hl, zero_mul, zero_mul] at hl1
      rw [hcq1] at hl1
      exact hcb1 hl1
    · exact zDistance_le_four_of_det_pi1_ab_units_pi0 ha1 hb1 hc1 hdet ha0 hb0

/-- **Theorem A (`e₁`-non-principal ⇒ `d_Z ≤ 4`)**: on `V₄ × ℤ₃`, whenever the `𝔽₄[V₄]`
projection of `(a, b, c)` is non-principal, `(groupCode a b c).zDistance ≤ 4`. -/
private theorem zDistance_le_four_of_not_isPrincipalTriple_pi1 {a b c : V4Z3 → F2}
    (hnotP1 : ¬ IsPrincipalTriple (pi1 (toAlg a)) (pi1 (toAlg b)) (pi1 (toAlg c))) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hunit4 : ∀ r : AddMonoidAlgebra F4 V4, augV4 r ≠ 0 → ∃ ri, r * ri = 1 :=
    fun r hr => ⟨augV4 r • r, mul_inv_v4_f4 hr⟩
  have hinv4 : ∀ c : F4, c ≠ 0 → ∃ d : F4, c * d = 1 :=
    fun c hc => ⟨F4.inv c, f4_mul_inv hc⟩
  obtain ⟨ha1, hb1, hc1, hdet⟩ :=
    augV4_zero_and_exists_det_ne_zero_of_not_isPrincipalTriple_v4
      two_eq_zero_f4 (fun _ _ => f4_mul_eq_zero) hinv4 hunit4 hnotP1
  rcases hdet with hab | hac | hbc
  · exact zDistance_le_four_of_det_pi1_ab ha1 hb1 hc1 hab
  · rw [← zDistance_swap12]
    exact zDistance_le_four_of_det_pi1_ab ha1 hc1 hb1 hac
  · rw [← zDistance_swap01, ← zDistance_swap12]
    exact zDistance_le_four_of_det_pi1_ab hb1 hc1 ha1 hbc

end TheoremA

/-! ### Part 5: Theorem B1 (`e₀`-non-principal and two `e₁`-components in `m₁` ⇒ `d_Z ≤ 4`) -/

section TheoremB1

private def e0Vec : V4Z3 → F2 :=
  ptVec (0, 0) 0 + ptVec (0, 0) 1 + ptVec (0, 0) 2

private theorem hammingNorm_e0Vec_le : hammingNorm e0Vec ≤ 3 := by
  have h1 := hammingNorm_add_le_t12 (ptVec (0, 0) 0 + ptVec (0, 0) 1) (ptVec (0, 0) 2)
  have h2 := hammingNorm_add_le_t12 (ptVec (0, 0) 0) (ptVec (0, 0) 1)
  simp only [hammingNorm_ptVec] at h1 h2
  dsimp only [e0Vec]; omega

private theorem pi0_e0Vec : pi0 (toAlg e0Vec) = 1 := by
  have heq : toAlg e0Vec = e0Alg := by
    simp only [e0Vec, e0Alg, map_add, toAlg_ptVec]
  rw [heq, pi0_e0Alg]

private theorem pi1_e0Vec : pi1 (toAlg e0Vec) = 0 := by
  have heq : toAlg e0Vec = e0Alg := by
    simp only [e0Vec, e0Alg, map_add, toAlg_ptVec]
  rw [heq, pi1_e0Alg]

private def sVec (d : V4) (t : ZMod 3) : V4Z3 → F2 :=
  ptVec (0, 0) t + ptVec d t

private theorem hammingNorm_sVec_le (d : V4) (t : ZMod 3) : hammingNorm (sVec d t) ≤ 2 := by
  have h := hammingNorm_add_le_t12 (ptVec (0, 0) t) (ptVec d t)
  rw [hammingNorm_ptVec, hammingNorm_ptVec] at h
  exact h

private theorem pi0_sVec (d : V4) (t : ZMod 3) :
    pi0 (toAlg (sVec d t)) = AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single d 1 := by
  simp only [sVec, map_add, pi0_ptVec]

private theorem pi1_sVec (d : V4) (t : ZMod 3) :
    pi1 (toAlg (sVec d t)) =
      AddMonoidAlgebra.single (0, 0) (omegaPow t) + AddMonoidAlgebra.single d (omegaPow t) := by
  simp only [sVec, map_add, pi1_ptVec]

private theorem augV4_pi0_sVec (d : V4) (t : ZMod 3) : augV4 (pi0 (toAlg (sVec d t))) = 0 := by
  rw [pi0_sVec, augV4_add, augV4_single, augV4_single]; decide

private theorem augV4_pi1_sVec (d : V4) (t : ZMod 3) : augV4 (pi1 (toAlg (sVec d t))) = 0 := by
  rw [pi1_sVec, augV4_add, augV4_single, augV4_single, add_self_k two_eq_zero_f4]

private theorem coordV4_pi0_sVec (d : V4) (t : ZMod 3) :
    coordV4 (pi0 (toAlg (sVec d t))) = d := by
  rw [pi0_sVec, coordV4_add, coordV4_single_00]
  rcases v4_cases d with rfl | rfl | rfl | rfl
  · rw [coordV4_single_00]; ext <;> decide
  · rw [coordV4_single_10]; ext <;> decide
  · rw [coordV4_single_01]; ext <;> decide
  · rw [coordV4_single_11]; ext <;> decide

private theorem coordV4_pi1_sVec (d : V4) (t : ZMod 3) :
    coordV4 (pi1 (toAlg (sVec d t))) = (f2ToF4 d.1 * omegaPow t, f2ToF4 d.2 * omegaPow t) := by
  rw [pi1_sVec, coordV4_add, coordV4_single_00]
  rcases v4_cases d with rfl | rfl | rfl | rfl
  · rw [coordV4_single_00]; ext <;> simp [show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_10]; ext <;> simp [show f2ToF4 1 = 1 from rfl, show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_01]; ext <;> simp [show f2ToF4 1 = 1 from rfl, show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_11]; ext <;> simp [show f2ToF4 1 = 1 from rfl]

private theorem det2_f2_ne_zero_iff {p q : V4} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    det2 p q ≠ 0 ↔ p ≠ q := by
  rcases v4_cases p with rfl | rfl | rfl | rfl <;>
  rcases v4_cases q with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hp | exact absurd rfl hq | decide

private theorem det2_f4_of_v4 {p q : V4} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) (hne : p ≠ q) :
    det2 (f2ToF4 p.1, f2ToF4 p.2) (f2ToF4 q.1, f2ToF4 q.2) = 1 := by
  rcases v4_cases p with rfl | rfl | rfl | rfl <;>
  rcases v4_cases q with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hp | exact absurd rfl hq | exact absurd rfl hne | decide

/-- Structural trichotomy for any `r1 ∈ m₁` (`augV4 r1 = 0`): either `r1` admits a weight-`≤ 4`
annihilator hitting EVERY nonzero `d : V4` in `coordV4 ∘ pi0`, OR `r1` is supported on a single
`V4`-direction `vr ≠ (0, 0)` modulo `socleV4 F4`. -/
private theorem m1_ann_or_single_dir {r1 : AddMonoidAlgebra F4 V4} (hr1 : augV4 r1 = 0) :
    (∀ d : V4, d ≠ (0, 0) → ∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧
      augV4 (pi0 (toAlg q)) = 0 ∧ coordV4 (pi0 (toAlg q)) = d ∧ r1 * pi1 (toAlg q) = 0) ∨
    (∃ (vr : V4) (α β : F4), vr ≠ (0, 0) ∧ α ≠ 0 ∧
      r1 = α • (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vr 1) +
        β • socleV4 F4) := by
  by_cases hcr : coordV4 r1 = (0, 0)
  · left
    intro d _
    refine ⟨sVec d 0, (hammingNorm_sVec_le d 0).trans (by omega), augV4_pi0_sVec d 0,
      coordV4_pi0_sVec d 0, ?_⟩
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hr1 (augV4_pi1_sVec d 0), hcr, det2,
      zero_mul, zero_mul, add_zero, zero_smul]
  · let c0 := r1.coeff (0, 0)
    let r1' : AddMonoidAlgebra F4 V4 := r1 + c0 • socleV4 F4
    have hc00 : r1'.coeff (0, 0) = 0 := by
      dsimp only [r1']
      rw [coeff_add_apply, coeff_smul_apply, coeff_socleV4, mul_one, add_self_k two_eq_zero_f4]
    have hr1'_aug : augV4 r1' = 0 := by
      dsimp only [r1']
      rw [augV4_add, hr1, zero_add]
      dsimp only [augV4]; simp only [coeff_smul_apply, coeff_socleV4, mul_one]
      calc c0 + c0 + c0 + c0 = (c0 + c0) + (c0 + c0) := by ring
        _ = 0 := by rw [add_self_k two_eq_zero_f4]
    have hr1'_coord : coordV4 r1' = coordV4 r1 := by
      dsimp only [r1']
      rw [coordV4_add, coordV4_smul, coordV4_socleV4 two_eq_zero_f4]
      ext <;> simp
    have hsum3 : r1'.coeff (1, 0) + r1'.coeff (0, 1) + r1'.coeff (1, 1) = 0 := by
      have h := hr1'_aug; dsimp only [augV4] at h; rw [hc00, zero_add] at h; exact h
    by_cases hnz : r1'.coeff (1, 0) ≠ 0 ∧ r1'.coeff (0, 1) ≠ 0 ∧ r1'.coeff (1, 1) ≠ 0
    · left
      -- All 3 nonzero coords: qA, qB, qC hit (1,1), (0,1), (1,0) respectively!
      let qA : V4Z3 → F2 := pairVec (1, 1) (r1'.coeff (1, 1)) +
        unitLiftVec (1, 0) (r1'.coeff (1, 0)) + unitLiftVec (0, 1) (r1'.coeff (0, 1))
      let qB : V4Z3 → F2 := pairVec (0, 1) (r1'.coeff (0, 1)) +
        unitLiftVec (1, 0) (r1'.coeff (1, 0)) + unitLiftVec (1, 1) (r1'.coeff (1, 1))
      let qC : V4Z3 → F2 := pairVec (1, 0) (r1'.coeff (1, 0)) +
        unitLiftVec (0, 1) (r1'.coeff (0, 1)) + unitLiftVec (1, 1) (r1'.coeff (1, 1))
      have hpi1_eq : ∀ q : V4Z3 → F2,
          pi1 (toAlg q) = AddMonoidAlgebra.single (1, 0) (r1'.coeff (1, 0)) +
            AddMonoidAlgebra.single (0, 1) (r1'.coeff (0, 1)) +
            AddMonoidAlgebra.single (1, 1) (r1'.coeff (1, 1)) →
          r1 * pi1 (toAlg q) = 0 := fun q hq => by
        have hr1q : pi1 (toAlg q) = r1' := by
          rw [hq]; ext v; simp only [coeff_add_apply, coeff_single_apply]
          rcases v4_cases v with rfl | rfl | rfl | rfl <;>
            simp [hc00, show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
              show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
              show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
              show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
              show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
              show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
              show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide,
              show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
              show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide]
        rw [hr1q, mul_eq_det_smul_socleV4 two_eq_zero_f4 hr1 hr1'_aug, hr1'_coord,
          det2_self two_eq_zero_f4, zero_smul]
      intro d hd
      rcases v4_cases d with rfl | rfl | rfl | rfl
      · exact absurd rfl hd
      · refine ⟨qC, ?_, ?_, ?_,
            hpi1_eq qC (by simp only [qC, map_add, pi1_pairVec, pi1_unitLiftVec])⟩
        · have h1 := hammingNorm_add_le_t12 (pairVec (1, 0) (r1'.coeff (1, 0)) +
            unitLiftVec (0, 1) (r1'.coeff (0, 1))) (unitLiftVec (1, 1) (r1'.coeff (1, 1)))
          have h2 := hammingNorm_add_le_t12 (pairVec (1, 0) (r1'.coeff (1, 0)))
            (unitLiftVec (0, 1) (r1'.coeff (0, 1)))
          have n1 := hammingNorm_pairVec_le (1, 0) (r1'.coeff (1, 0))
          have n2 := hammingNorm_unitLiftVec_le (0, 1) (r1'.coeff (0, 1))
          have n3 := hammingNorm_unitLiftVec_le (1, 1) (r1'.coeff (1, 1))
          dsimp only [qC]; split_ifs at n1 n2 n3 <;> omega
        · simp only [qC, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.2.1, hnz.2.2, ↓reduceIte,
            zero_add, augV4_add, augV4_single]; decide
        · simp only [qC, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.2.1, hnz.2.2, ↓reduceIte,
            zero_add, coordV4_add, coordV4_single_01, coordV4_single_11]; ext <;> decide
      · refine ⟨qB, ?_, ?_, ?_,
            hpi1_eq qB (by simp only [qB, map_add, pi1_pairVec, pi1_unitLiftVec]; abel)⟩
        · have h1 := hammingNorm_add_le_t12 (pairVec (0, 1) (r1'.coeff (0, 1)) +
            unitLiftVec (1, 0) (r1'.coeff (1, 0))) (unitLiftVec (1, 1) (r1'.coeff (1, 1)))
          have h2 := hammingNorm_add_le_t12 (pairVec (0, 1) (r1'.coeff (0, 1)))
            (unitLiftVec (1, 0) (r1'.coeff (1, 0)))
          have n1 := hammingNorm_pairVec_le (0, 1) (r1'.coeff (0, 1))
          have n2 := hammingNorm_unitLiftVec_le (1, 0) (r1'.coeff (1, 0))
          have n3 := hammingNorm_unitLiftVec_le (1, 1) (r1'.coeff (1, 1))
          dsimp only [qB]; split_ifs at n1 n2 n3 <;> omega
        · simp only [qB, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.1, hnz.2.2, ↓reduceIte,
            zero_add, augV4_add, augV4_single]; decide
        · simp only [qB, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.1, hnz.2.2, ↓reduceIte,
            zero_add, coordV4_add, coordV4_single_10, coordV4_single_11]; ext <;> decide
      · refine ⟨qA, ?_, ?_, ?_,
            hpi1_eq qA (by simp only [qA, map_add, pi1_pairVec, pi1_unitLiftVec]; abel)⟩
        · have h1 := hammingNorm_add_le_t12 (pairVec (1, 1) (r1'.coeff (1, 1)) +
            unitLiftVec (1, 0) (r1'.coeff (1, 0))) (unitLiftVec (0, 1) (r1'.coeff (0, 1)))
          have h2 := hammingNorm_add_le_t12 (pairVec (1, 1) (r1'.coeff (1, 1)))
            (unitLiftVec (1, 0) (r1'.coeff (1, 0)))
          have n1 := hammingNorm_pairVec_le (1, 1) (r1'.coeff (1, 1))
          have n2 := hammingNorm_unitLiftVec_le (1, 0) (r1'.coeff (1, 0))
          have n3 := hammingNorm_unitLiftVec_le (0, 1) (r1'.coeff (0, 1))
          dsimp only [qA]; split_ifs at n1 n2 n3 <;> omega
        · simp only [qA, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.1, hnz.2.1, ↓reduceIte,
            zero_add, augV4_add, augV4_single]; decide
        · simp only [qA, map_add, pi0_pairVec, pi0_unitLiftVec, hnz.1, hnz.2.1, ↓reduceIte,
            zero_add, coordV4_add, coordV4_single_10, coordV4_single_01]; ext <;> decide
    · right
      have hzero : r1'.coeff (1, 0) = 0 ∨ r1'.coeff (0, 1) = 0 ∨ r1'.coeff (1, 1) = 0 := by
        by_contra hall; push Not at hall; exact hnz hall
      have hrec : r1 = r1' + c0 • socleV4 F4 := by
        dsimp only [r1']
        ext v; simp only [coeff_add_apply, coeff_smul_apply]
        calc r1.coeff v = r1.coeff v + (c0 * (socleV4 F4).coeff v + c0 * (socleV4 F4).coeff v) := by
              rw [add_self_k two_eq_zero_f4, add_zero]
          _ = _ := by ring
      have heq_char2 : ∀ x y : F4, x + y = 0 → x = y := fun x y hxy => by
        calc x = x + (y + y) := by rw [add_self_k two_eq_zero_f4, add_zero]
          _ = (x + y) + y := by ring
          _ = y := by rw [hxy, zero_add]
      rcases hzero with h10 | h01 | h11
      · rw [h10, zero_add] at hsum3
        have heq := heq_char2 _ _ hsum3
        have hα : r1'.coeff (1, 1) ≠ 0 := fun h0 => by
          apply hcr; rw [← hr1'_coord]; ext
          · simp [coordV4, h10, h0]
          · simp [coordV4, heq, h0]
        refine ⟨(1, 0), r1'.coeff (1, 1), r1'.coeff (1, 1) + c0, by decide, hα, ?_⟩
        rw [hrec]; ext v
        simp only [coeff_add_apply, coeff_smul_apply, coeff_single_apply, coeff_socleV4, mul_one]
        rcases v4_cases v with rfl | rfl | rfl | rfl
        · rw [hc00, zero_add]
          simp only [↓reduceIte, show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide, add_zero]
          calc c0 = (r1'.coeff (1, 1) + r1'.coeff (1, 1)) + c0 := by
                rw [add_self_k two_eq_zero_f4, zero_add]
            _ = _ := by ring
        · rw [h10, zero_add]
          simp only [↓reduceIte, show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide, zero_add]
          calc c0 = (r1'.coeff (1, 1) + r1'.coeff (1, 1)) + c0 := by
                rw [add_self_k two_eq_zero_f4, zero_add]
            _ = _ := by ring
        · rw [heq]
          simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
            show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide, ↓reduceIte, add_zero, mul_zero,
            zero_add]
        · simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
            show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide, ↓reduceIte, add_zero, mul_zero,
            zero_add]
      · rw [h01, add_zero] at hsum3
        have heq := heq_char2 _ _ hsum3
        have hα : r1'.coeff (1, 1) ≠ 0 := fun h0 => by
          apply hcr; rw [← hr1'_coord]; ext
          · simp [coordV4, heq, h0]
          · simp [coordV4, h01, h0]
        refine ⟨(0, 1), r1'.coeff (1, 1), r1'.coeff (1, 1) + c0, by decide, hα, ?_⟩
        rw [hrec]; ext v
        simp only [coeff_add_apply, coeff_smul_apply, coeff_single_apply, coeff_socleV4, mul_one]
        rcases v4_cases v with rfl | rfl | rfl | rfl
        · rw [hc00, zero_add]
          simp only [↓reduceIte, show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide, add_zero]
          calc c0 = (r1'.coeff (1, 1) + r1'.coeff (1, 1)) + c0 := by
                rw [add_self_k two_eq_zero_f4, zero_add]
            _ = _ := by ring
        · rw [heq]
          simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
            show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide, ↓reduceIte, add_zero, mul_zero,
            zero_add]
        · rw [h01, zero_add]
          simp only [↓reduceIte, show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide, zero_add]
          calc c0 = (r1'.coeff (1, 1) + r1'.coeff (1, 1)) + c0 := by
                rw [add_self_k two_eq_zero_f4, zero_add]
            _ = _ := by ring
        · simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
            show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide, ↓reduceIte, add_zero, mul_zero,
            zero_add]
      · rw [h11, add_zero] at hsum3
        have heq := heq_char2 _ _ hsum3
        have hα : r1'.coeff (0, 1) ≠ 0 := fun h0 => by
          apply hcr; rw [← hr1'_coord]; ext
          · simp [coordV4, heq, h0, h11]
          · simp [coordV4, h0, h11]
        refine ⟨(1, 1), r1'.coeff (0, 1), r1'.coeff (0, 1) + c0, by decide, hα, ?_⟩
        rw [hrec]; ext v
        simp only [coeff_add_apply, coeff_smul_apply, coeff_single_apply, coeff_socleV4, mul_one]
        rcases v4_cases v with rfl | rfl | rfl | rfl
        · rw [hc00, zero_add]
          simp only [↓reduceIte, show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide, add_zero]
          calc c0 = (r1'.coeff (0, 1) + r1'.coeff (0, 1)) + c0 := by
                rw [add_self_k two_eq_zero_f4, zero_add]
            _ = _ := by ring
        · rw [heq]
          simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
            show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide, ↓reduceIte, add_zero, mul_zero,
            zero_add]
        · simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
            show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide, ↓reduceIte, add_zero, mul_zero,
            zero_add]
        · rw [h11, zero_add]
          simp only [↓reduceIte, show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide, zero_add]
          calc c0 = (r1'.coeff (0, 1) + r1'.coeff (0, 1)) + c0 := by
                rw [add_self_k two_eq_zero_f4, zero_add]
            _ = _ := by ring

private theorem coordV4_single_dir_f4 (vr : V4) (α β : F4) :
    coordV4 (α • (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vr 1) +
      β • socleV4 F4) = (α * f2ToF4 vr.1, α * f2ToF4 vr.2) := by
  rw [coordV4_add, coordV4_smul, coordV4_smul, coordV4_socleV4 two_eq_zero_f4, coordV4_add,
    coordV4_single_00]
  rcases v4_cases vr with rfl | rfl | rfl | rfl
  · rw [coordV4_single_00]; ext <;> simp [show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_10]; ext <;> simp [show f2ToF4 1 = 1 from rfl, show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_01]; ext <;> simp [show f2ToF4 1 = 1 from rfl, show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_11]; ext <;> simp [show f2ToF4 1 = 1 from rfl]

private theorem mul_single_dir_f4 {vs : V4} (hvs : vs ≠ (0, 0)) (v : V4) :
    (AddMonoidAlgebra.single (0, 0) (1 : F4) + AddMonoidAlgebra.single vs 1) *
      AddMonoidAlgebra.single v 1 =
    if v = (0, 0) ∨ v = vs then
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vs 1
    else
      (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vs 1) + socleV4 F4 := by
  rcases v4_cases vs with rfl | rfl | rfl | rfl
  · exact absurd rfl hvs
  · rcases v4_cases v with rfl | rfl | rfl | rfl <;>
    · split_ifs with hcond
      · first
        | (exfalso; revert hcond; decide)
        | (ext u; rw [add_mul, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single]
           simp only [coeff_add_apply, coeff_single_apply]
           rcases v4_cases u with rfl | rfl | rfl | rfl <;> decide)
      · first
        | (exfalso; revert hcond; decide)
        | (ext u; rw [add_mul, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single]
           simp only [coeff_add_apply, coeff_single_apply, coeff_socleV4]
           rcases v4_cases u with rfl | rfl | rfl | rfl <;> decide)
  · rcases v4_cases v with rfl | rfl | rfl | rfl <;>
    · split_ifs with hcond
      · first
        | (exfalso; revert hcond; decide)
        | (ext u; rw [add_mul, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single]
           simp only [coeff_add_apply, coeff_single_apply]
           rcases v4_cases u with rfl | rfl | rfl | rfl <;> decide)
      · first
        | (exfalso; revert hcond; decide)
        | (ext u; rw [add_mul, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single]
           simp only [coeff_add_apply, coeff_single_apply, coeff_socleV4]
           rcases v4_cases u with rfl | rfl | rfl | rfl <;> decide)
  · rcases v4_cases v with rfl | rfl | rfl | rfl <;>
    · split_ifs with hcond
      · first
        | (exfalso; revert hcond; decide)
        | (ext u; rw [add_mul, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single]
           simp only [coeff_add_apply, coeff_single_apply]
           rcases v4_cases u with rfl | rfl | rfl | rfl <;> decide)
      · first
        | (exfalso; revert hcond; decide)
        | (ext u; rw [add_mul, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single]
           simp only [coeff_add_apply, coeff_single_apply, coeff_socleV4]
           rcases v4_cases u with rfl | rfl | rfl | rfl <;> decide)

private theorem exists_shift_family_F1 {b c : V4Z3 → F2}
    (hb0 : augV4 (pi0 (toAlg b)) = 0) (hc0 : augV4 (pi0 (toAlg c)) = 0)
    {vs : V4} (hvs : vs ≠ (0, 0))
    (hcb : coordV4 (pi0 (toAlg b)) ≠ (0, 0))
    (hbc_coord : coordV4 (pi0 (toAlg b)) = coordV4 (pi0 (toAlg c)))
    (hvs_ne : vs ≠ coordV4 (pi0 (toAlg b))) :
    ∃ sh : V4, (sh = (0, 0) ∨ sh = vs) ∧
      pi0 (toAlg b) + pi0 (toAlg c) * AddMonoidAlgebra.single sh 1 = 0 ∧
      pi0 (toAlg b) + pi0 (toAlg c) *
        AddMonoidAlgebra.single (sh + coordV4 (pi0 (toAlg b))) 1 = 0 := by
  let hs : V4 := coordV4 (pi0 (toAlg b))
  have hinv_hs : pi0 (toAlg c) * AddMonoidAlgebra.single hs 1 = pi0 (toAlg c) := by
    have hdiff : pi0 (toAlg c) * (AddMonoidAlgebra.single (0, 0) 1 +
        AddMonoidAlgebra.single hs 1) = 0 := by
      have haug : augV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single hs 1) = 0 := by
        rw [augV4_add, augV4_single, augV4_single]; decide
      have hcs : coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single hs 1) = hs := by
        rw [← pi0_sVec hs 0]; exact coordV4_pi0_sVec hs 0
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 haug, hcs, ← hbc_coord]
      dsimp only [hs]; rw [det2_self two_eq_zero_f2_t12, zero_smul]
    rw [mul_add, mul_single_zero_v4, one_smul] at hdiff
    calc pi0 (toAlg c) * AddMonoidAlgebra.single hs 1
        = (pi0 (toAlg c) + pi0 (toAlg c)) + pi0 (toAlg c) * AddMonoidAlgebra.single hs 1 := by
            rw [add_self_alg_f2_v4, zero_add]
      _ = pi0 (toAlg c) + (pi0 (toAlg c) + pi0 (toAlg c) * AddMonoidAlgebra.single hs 1) := by
            abel
      _ = pi0 (toAlg c) := by rw [hdiff, add_zero]
  have hflip_vs : pi0 (toAlg c) * AddMonoidAlgebra.single vs 1 = pi0 (toAlg c) + socleV4 F2 := by
    have hdiff : pi0 (toAlg c) * (AddMonoidAlgebra.single (0, 0) 1 +
        AddMonoidAlgebra.single vs 1) = socleV4 F2 := by
      have haug : augV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single vs 1) = 0 := by
        rw [augV4_add, augV4_single, augV4_single]; decide
      have hcs : coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single vs 1) = vs := by
        rw [← pi0_sVec vs 0]; exact coordV4_pi0_sVec vs 0
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 haug, hcs, ← hbc_coord]
      have hdet1 : det2 hs vs = 1 := by
        have hne : det2 hs vs ≠ 0 := (det2_f2_ne_zero_iff hcb hvs).2 hvs_ne.symm
        exact (f2_cases_t12 _).resolve_left hne
      dsimp only [hs] at hdet1 ⊢
      rw [hdet1, one_smul]
    rw [mul_add, mul_single_zero_v4, one_smul] at hdiff
    calc pi0 (toAlg c) * AddMonoidAlgebra.single vs 1
        = (pi0 (toAlg c) + pi0 (toAlg c)) + pi0 (toAlg c) * AddMonoidAlgebra.single vs 1 := by
            rw [add_self_alg_f2_v4, zero_add]
      _ = pi0 (toAlg c) + (pi0 (toAlg c) + pi0 (toAlg c) * AddMonoidAlgebra.single vs 1) := by
            abel
      _ = pi0 (toAlg c) + socleV4 F2 := by rw [hdiff]
  have hbc_diff_aug : augV4 (pi0 (toAlg b) + pi0 (toAlg c)) = 0 := by
    rw [augV4_add, hb0, hc0, add_zero]
  have hbc_diff_coord : coordV4 (pi0 (toAlg b) + pi0 (toAlg c)) = (0, 0) := by
    rw [coordV4_add, ← hbc_coord]; ext <;> exact F2.add_self _
  have hbc_soc := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero two_eq_zero_f2_t12
    hbc_diff_aug hbc_diff_coord
  have hbc_eq : pi0 (toAlg b) = pi0 (toAlg c) +
      (pi0 (toAlg b) + pi0 (toAlg c)).coeff (1, 1) • socleV4 F2 := by
    rw [← hbc_soc]
    calc pi0 (toAlg b) = pi0 (toAlg b) + (pi0 (toAlg c) + pi0 (toAlg c)) := by
          rw [add_self_alg_f2_v4, add_zero]
      _ = pi0 (toAlg c) + (pi0 (toAlg b) + pi0 (toAlg c)) := by abel
  rcases f2_cases_t12 ((pi0 (toAlg b) + pi0 (toAlg c)).coeff (1, 1)) with hε | hε
  · rw [hε, zero_smul, add_zero] at hbc_eq
    refine ⟨(0, 0), Or.inl rfl, ?_, ?_⟩
    · rw [mul_single_zero_v4, one_smul, hbc_eq, add_self_alg_f2_v4]
    · rw [v4_zero_add, hinv_hs, hbc_eq, add_self_alg_f2_v4]
  · rw [hε, one_smul] at hbc_eq
    refine ⟨vs, Or.inr rfl, ?_, ?_⟩
    · rw [hflip_vs, hbc_eq, add_self_alg_f2_v4]
    · have hmul_sum : pi0 (toAlg c) * AddMonoidAlgebra.single (vs + hs) 1 =
          (pi0 (toAlg c) * AddMonoidAlgebra.single hs 1) * AddMonoidAlgebra.single vs 1 := by
        rw [mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, add_comm]
      rw [hmul_sum, hinv_hs, hflip_vs, hbc_eq, add_self_alg_f2_v4]

/-- Helper for Family F1 in Theorem B1: when `b0, c0` share the same nonzero coordinate `hs` in
`m₀ / (J₀)`, and `b1, c1` share the same nonzero direction `vs ≠ hs` in `m₁ / (J₁)`, there is a
weight-`≤ 4` `Z`-logical `(0, ptVec (0, 0) 0, q2)` (with `augV4 (pi0 q1) = 1` ⇒ Rule 1). -/
private theorem zDistance_le_four_family_F1 {a b c : V4Z3 → F2}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    {vs : V4} {α β α' β' : F4} (hvs : vs ≠ (0, 0)) (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hcb : coordV4 (pi0 (toAlg b)) ≠ (0, 0))
    (hbc_coord : coordV4 (pi0 (toAlg b)) = coordV4 (pi0 (toAlg c)))
    (hvs_ne : vs ≠ coordV4 (pi0 (toAlg b)))
    (hb1_eq : pi1 (toAlg b) = α • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vs 1) + β • socleV4 F4)
    (hc1_eq : pi1 (toAlg c) = α' • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vs 1) + β' • socleV4 F4) :
    (groupCode a b c).zDistance ≤ 4 := by
  let hs : V4 := coordV4 (pi0 (toAlg b))
  obtain ⟨sh, hsh, hpi0_sh, hpi0_shhs⟩ :=
    exists_shift_family_F1 hb0 hc0 hvs hcb hbc_coord hvs_ne
  -- Now solve for x0, x1 : F4!
  let r : F4 := α * F4.inv α'
  have hr_ne : r ≠ 0 := fun h => by
    rcases f4_mul_eq_zero h with h0 | hinv
    · exact hα h0
    · have := f4_mul_inv hα'; rw [hinv, mul_zero] at this; exact (by decide : (0 : F4) ≠ 1) this
  let x1 : F4 := (β + β' * r) * F4.inv α'
  let x0 : F4 := r + x1
  have hsh_in : sh = (0, 0) ∨ sh = vs := hsh
  have hshhs_not : ¬(sh + hs = (0, 0) ∨ sh + hs = vs) := by
    rintro (h0 | hv)
    · rcases hsh with hsh0 | hshv
      · rw [hsh0, v4_zero_add] at h0; exact hcb h0
      · rw [hshv] at h0
        have : vs = hs := by
          calc vs = vs + (hs + hs) := by rw [v4_add_self, add_zero]
            _ = (vs + hs) + hs := by abel
            _ = hs := by rw [h0, v4_zero_add]
        exact hvs_ne this
    · rcases hsh with hsh0 | hshv
      · rw [hsh0, v4_zero_add] at hv; exact hvs_ne hv.symm
      · rw [hshv] at hv
        have : hs = (0, 0) := by
          calc hs = (vs + vs) + hs := by rw [v4_add_self, zero_add]
            _ = vs + (vs + hs) := by abel
            _ = vs + vs := by rw [hv]
            _ = (0, 0) := v4_add_self vs
        exact hcb this
  have hpi1_sol : pi1 (toAlg b) + pi1 (toAlg c) *
      (AddMonoidAlgebra.single sh x0 + AddMonoidAlgebra.single (sh + hs) x1) = 0 := by
    have hsm : ∀ (v : V4) (c : F4),
        AddMonoidAlgebra.single v c = c • AddMonoidAlgebra.single v (1 : F4) := fun v c => by
      ext u; rw [coeff_smul_apply, coeff_single_apply, coeff_single_apply]; split_ifs <;> simp
    rw [hsm sh x0, hsm (sh + hs) x1, mul_add, mul_smul_comm, mul_smul_comm, hb1_eq, hc1_eq]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    rw [mul_single_dir_f4 hvs sh, mul_single_dir_f4 hvs (sh + hs)]
    simp only [hsh_in, hshhs_not, ↓reduceIte]
    have hsoc_s : ∀ v : V4, socleV4 F4 * AddMonoidAlgebra.single v (1 : F4) = socleV4 F4 :=
      fun v => by rw [mul_comm, mul_socleV4, augV4_single, one_smul]
    rw [hsoc_s sh, hsoc_s (sh + hs)]
    let S := AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F4) +
      AddMonoidAlgebra.single vs 1
    change (α • S + β • socleV4 F4) +
      (x0 • (α' • S + β' • socleV4 F4) +
       x1 • (α' • (S + socleV4 F4) + β' • socleV4 F4)) = 0
    have hcomb : (α • S + β • socleV4 F4) +
        (x0 • (α' • S + β' • socleV4 F4) + x1 • (α' • (S + socleV4 F4) + β' • socleV4 F4)) =
        (α + α' * (x0 + x1)) • S + (β + β' * (x0 + x1) + α' * x1) • socleV4 F4 := by
      simp only [smul_add, smul_smul, add_smul, mul_add]
      have hcomm1 : x0 * α' = α' * x0 := mul_comm _ _
      have hcomm2 : x1 * α' = α' * x1 := mul_comm _ _
      have hcomm3 : x0 * β' = β' * x0 := mul_comm _ _
      have hcomm4 : x1 * β' = β' * x1 := mul_comm _ _
      rw [hcomm1, hcomm2, hcomm3, hcomm4]
      abel
    rw [hcomb]
    have hx01 : x0 + x1 = r := by
      dsimp only [x0]; rw [add_assoc, add_self_k two_eq_zero_f4, add_zero]
    have hcoeff1 : α + α' * (x0 + x1) = 0 := by
      rw [hx01]; dsimp only [r]
      calc α + α' * (α * F4.inv α') = α + α * (α' * F4.inv α') := by ring
        _ = α + α * 1 := by rw [f4_mul_inv hα']
        _ = α + α := by rw [mul_one]
        _ = 0 := add_self_k two_eq_zero_f4 _
    have hcoeff2 : β + β' * (x0 + x1) + α' * x1 = 0 := by
      rw [hx01]; dsimp only [x1]
      calc β + β' * r + α' * ((β + β' * r) * F4.inv α')
          = (β + β' * r) + (β + β' * r) * (α' * F4.inv α') := by ring
        _ = (β + β' * r) + (β + β' * r) * 1 := by rw [f4_mul_inv hα']
        _ = (β + β' * r) + (β + β' * r) := by rw [mul_one]
        _ = 0 := add_self_k two_eq_zero_f4 _
    rw [hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero]
  -- Build q2 of weight ≤ 3 matching pi0 and pi1!
  have hex_q2 : ∃ q2 : V4Z3 → F2, hammingNorm q2 ≤ 3 ∧
      pi0 (toAlg b) + pi0 (toAlg c) * pi0 (toAlg q2) = 0 ∧
      pi1 (toAlg b) + pi1 (toAlg c) * pi1 (toAlg q2) = 0 := by
    by_cases hx0 : x0 = 0
    · refine ⟨unitLiftVec (sh + hs) x1,
        (hammingNorm_unitLiftVec_le _ _).trans (by split_ifs <;> omega), ?_, ?_⟩
      · have hx1ne : x1 ≠ 0 := fun h => hr_ne (by
          have : x0 + x1 = r := by
            dsimp only [x0]; rw [add_assoc, add_self_k two_eq_zero_f4, add_zero]
          rw [hx0, h, add_zero] at this; exact this.symm)
        simp only [pi0_unitLiftVec, hx1ne, ↓reduceIte]; exact hpi0_shhs
      · rw [pi1_unitLiftVec]
        simpa [hx0] using hpi1_sol
    · refine ⟨unitLiftVec sh x0 + pairVec (sh + hs) x1, ?_, ?_, ?_⟩
      · have h := hammingNorm_add_le_t12 (unitLiftVec sh x0) (pairVec (sh + hs) x1)
        have n1 := hammingNorm_unitLiftVec_le sh x0
        have n2 := hammingNorm_pairVec_le (sh + hs) x1
        split_ifs at n1 n2 <;> omega
      · rw [map_add, map_add, pi0_unitLiftVec, pi0_pairVec, add_zero]
        simp only [hx0, ↓reduceIte]; exact hpi0_sh
      · rw [map_add, map_add, pi1_unitLiftVec, pi1_pairVec]; exact hpi1_sol
  obtain ⟨q2, hwt2, hq2_0, hq2_1⟩ := hex_q2
  refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := ptVec (0, 0) 0) (q2 := q2)
    ?_ ?_ (fun hmem => ?_) ?_
  · simp only [map_zero, mul_zero, zero_add, pi0_ptVec, mul_single_zero_v4, one_smul]
    exact hq2_0
  · simp only [map_zero, mul_zero, zero_add, pi1_ptVec, omegaPow_zero, mul_single_zero_v4, one_smul]
    exact hq2_1
  · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
    rw [pi0_ptVec, augV4_single] at haug
    exact one_ne_zero haug.2.1
  · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
    rw [h0, hammingNorm_ptVec]; omega

/-- Helper for Theorem B1 when `coordV4 (pi0 c) = (0, 0)` (so `pi0 c = socleV4 F2`) and
`coordV4 (pi0 b) ≠ (0, 0)` while `pi1 b` has a single direction `vb ≠ coordV4 (pi0 b)`. -/
private theorem zDistance_le_four_c0_socle {a b c : V4Z3 → F2}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0) (hc0_ne : pi0 (toAlg c) ≠ 0)
    (hcc0 : coordV4 (pi0 (toAlg c)) = (0, 0))
    (hdet_ab : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0)
    (hc1 : augV4 (pi1 (toAlg c)) = 0)
    {vb : V4} {α β : F4} (hvb : vb ≠ (0, 0)) (hα : α ≠ 0)
    (hvb_ne : vb ≠ coordV4 (pi0 (toAlg b)))
    (hb1_eq : pi1 (toAlg b) = α • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vb 1) + β • socleV4 F4) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hcb0 : coordV4 (pi0 (toAlg b)) ≠ (0, 0) := fun h => by
    rw [h, det2, mul_zero, mul_zero, add_zero] at hdet_ab; exact hdet_ab rfl
  have hc0_soc : pi0 (toAlg c) = socleV4 F2 := by
    have hs := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero two_eq_zero_f2_t12 hc0 hcc0
    rcases f2_cases_t12 ((pi0 (toAlg c)).coeff (1, 1)) with h0 | h1
    · rw [h0, zero_smul] at hs; exact absurd hs hc0_ne
    · rw [h1, one_smul] at hs; exact hs
  have hb1_aug : augV4 (pi1 (toAlg b)) = 0 := by
    rw [hb1_eq, augV4_add]
    have h1 : augV4 (α • (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F4) +
        AddMonoidAlgebra.single vb 1)) = 0 := by
      dsimp only [augV4]
      simp only [coeff_smul_apply, coeff_add_apply, coeff_single_apply]
      rcases v4_cases vb with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hvb |
        (simp only [show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 0) by decide,
          show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
          show ((0 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
          show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
          show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide,
          show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide,
          show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
          show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
          show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide,
          show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
          show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide,
          show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide,
          ↓reduceIte, add_zero, zero_add, mul_zero, mul_one]; exact add_self_k two_eq_zero_f4 _)
    have h2 : augV4 (β • socleV4 F4) = 0 := by
      dsimp only [augV4]; simp only [coeff_smul_apply, coeff_socleV4, mul_one]
      calc β + β + β + β = (β + β) + (β + β) := by ring
        _ = 0 := by rw [add_self_k two_eq_zero_f4]
    rw [h1, h2, add_zero]
  by_cases hcc1 : coordV4 (pi1 (toAlg c)) = (0, 0)
  · -- Family F2 (wt = 2 + 1 = 3, augV4 (pi0 q2) = 1 ⇒ Rule 1!).
    have hc1_soc := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero two_eq_zero_f4 hc1 hcc1
    let γ := (pi1 (toAlg c)).coeff (1, 1)
    by_cases hγ : γ = 0
    · rw [show (pi1 (toAlg c)).coeff (1, 1) = γ from rfl, hγ, zero_smul] at hc1_soc
      refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec vb 0)
        (q2 := ptVec (0, 0) 0) ?_ ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add, pi0_ptVec, hc0_soc]
        rw [mul_single_zero_v4, one_smul]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 (augV4_pi0_sVec vb 0), coordV4_pi0_sVec]
        have hd1 : det2 (coordV4 (pi0 (toAlg b))) vb = 1 :=
          (f2_cases_t12 _).resolve_left ((det2_f2_ne_zero_iff hcb0 hvb).2 hvb_ne.symm)
        rw [hd1, one_smul]; exact add_self_alg_f2_v4 _
      · simp only [map_zero, mul_zero, zero_add, hc1_soc, zero_mul, add_zero]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1_aug (augV4_pi1_sVec vb 0), hb1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
            (f2ToF4 vb.1 * 1, f2ToF4 vb.2 * 1) = 0 := by
          dsimp only [det2]; rw [mul_one, mul_one]
          calc α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.2 * f2ToF4 vb.1
              = α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.1 * f2ToF4 vb.2 := by ring
            _ = 0 := add_self_k two_eq_zero_f4 _
        rw [hd0, zero_smul]
      · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
        rw [pi0_ptVec, augV4_single] at haug
        exact one_ne_zero haug.2.2
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        have h1 := hammingNorm_sVec_le vb 0
        rw [h0, hammingNorm_ptVec]; omega
    · -- γ ≠ 0: pick v3 = coordV4 b0 + vb (distinct from 0, coordV4 b0, vb)!
      let v3 : V4 := coordV4 (pi0 (toAlg b)) + vb
      have hv3_ne0 : v3 ≠ (0, 0) := fun h => hvb_ne (by
        dsimp only [v3] at h
        calc vb = (coordV4 (pi0 (toAlg b)) + coordV4 (pi0 (toAlg b))) + vb := by
              rw [v4_add_self, zero_add]
          _ = coordV4 (pi0 (toAlg b)) + (coordV4 (pi0 (toAlg b)) + vb) := by abel
          _ = coordV4 (pi0 (toAlg b)) := by rw [h, v4_add_zero])
      have hv3_neb : v3 ≠ coordV4 (pi0 (toAlg b)) := fun h => hvb (by
        dsimp only [v3] at h
        have := congrArg (coordV4 (pi0 (toAlg b)) + ·) h
        rw [← add_assoc, v4_add_self, zero_add] at this
        exact this)
      have hv3_nevb : v3 ≠ vb := fun h => hcb0 (by
        dsimp only [v3] at h
        have := congrArg (· + vb) h
        rw [add_assoc, v4_add_self, add_zero] at this
        exact this)
      obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hα hγ
      refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec v3 0)
        (q2 := ptVec (0, 0) k) ?_ ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add, pi0_ptVec, hc0_soc]
        rw [mul_single_zero_v4, one_smul]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 (augV4_pi0_sVec v3 0), coordV4_pi0_sVec]
        have hd1 : det2 (coordV4 (pi0 (toAlg b))) v3 = 1 :=
          (f2_cases_t12 _).resolve_left ((det2_f2_ne_zero_iff hcb0 hv3_ne0).2 hv3_neb.symm)
        rw [hd1, one_smul]; exact add_self_alg_f2_v4 _
      · simp only [map_zero, mul_zero, zero_add, pi1_ptVec]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1_aug (augV4_pi1_sVec v3 0), hb1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd1 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
            (f2ToF4 v3.1 * 1, f2ToF4 v3.2 * 1) = α := by
          have h1 := det2_f4_of_v4 hvb hv3_ne0 hv3_nevb.symm
          dsimp only [det2] at h1 ⊢
          calc α * f2ToF4 vb.1 * (f2ToF4 v3.2 * 1) + α * f2ToF4 vb.2 * (f2ToF4 v3.1 * 1)
              = α * (f2ToF4 vb.1 * f2ToF4 v3.2 + f2ToF4 vb.2 * f2ToF4 v3.1) := by ring
            _ = α * 1 := by rw [h1]
            _ = α := mul_one α
        rw [hd1, hc1_soc, mul_comm (γ • socleV4 F4), mul_smul_comm, mul_socleV4, augV4_single,
          smul_smul, ← add_smul, hk, zero_smul]
      · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
        rw [pi0_ptVec, augV4_single] at haug
        exact one_ne_zero haug.2.2
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        have h1 := hammingNorm_sVec_le v3 0
        rw [h0, hammingNorm_ptVec]; omega
  · -- coordV4 c1 ≠ (0, 0): pick s' ∈ {(1,0), (0,1)} with det2(coord c1, s') ≠ 0!
    have hex_s' : ∃ s' : V4, s' ≠ (0, 0) ∧
        det2 (coordV4 (pi1 (toAlg c))) (f2ToF4 s'.1, f2ToF4 s'.2) ≠ 0 := by
      by_cases h1 : (coordV4 (pi1 (toAlg c))).1 ≠ 0
      · refine ⟨(0, 1), by decide, ?_⟩
        simpa [det2, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl] using h1
      · push Not at h1
        have h2 : (coordV4 (pi1 (toAlg c))).2 ≠ 0 := fun h => hcc1 (Prod.ext h1 h)
        refine ⟨(1, 0), by decide, ?_⟩
        simpa [det2, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl] using h2
    obtain ⟨s', hs'_ne, hdet_c1⟩ := hex_s'
    obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hα hdet_c1
    refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec (coordV4 (pi0 (toAlg b))) 0)
      (q2 := sVec s' k) ?_ ?_ (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 (augV4_pi0_sVec _ 0), coordV4_pi0_sVec,
        det2_self two_eq_zero_f2_t12, zero_smul, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 (augV4_pi0_sVec _ k), hcc0, det2,
        zero_mul, zero_mul, add_zero, zero_smul]
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1_aug (augV4_pi1_sVec _ 0), hb1_eq,
        coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
      have hd1 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
          (f2ToF4 (coordV4 (pi0 (toAlg b))).1 * 1, f2ToF4 (coordV4 (pi0 (toAlg b))).2 * 1) = α := by
        have h1 := det2_f4_of_v4 hvb hcb0 hvb_ne
        dsimp only [det2] at h1 ⊢
        calc α * f2ToF4 vb.1 * (f2ToF4 (coordV4 (pi0 (toAlg b))).2 * 1) +
              α * f2ToF4 vb.2 * (f2ToF4 (coordV4 (pi0 (toAlg b))).1 * 1)
            = α * (f2ToF4 vb.1 * f2ToF4 (coordV4 (pi0 (toAlg b))).2 +
                f2ToF4 vb.2 * f2ToF4 (coordV4 (pi0 (toAlg b))).1) := by ring
          _ = α * 1 := by rw [h1]
          _ = α := mul_one α
      rw [hd1, mul_eq_det_smul_socleV4 two_eq_zero_f4 hc1 (augV4_pi1_sVec s' k),
        coordV4_pi1_sVec, ← add_smul]
      have hd2 : det2 (coordV4 (pi1 (toAlg c)))
          (f2ToF4 s'.1 * omegaPow k, f2ToF4 s'.2 * omegaPow k) =
          det2 (coordV4 (pi1 (toAlg c))) (f2ToF4 s'.1, f2ToF4 s'.2) * omegaPow k := by
        dsimp only [det2]; ring
      rw [hd2, hk, zero_smul]
    · -- (0, pi0 q1, pi0 q2) ∉ im H_Z^T(F2[V4]) because c0 = J0 forces aug w = 0 ⇒ coord z1 = 0!
      obtain ⟨u, v, w, h0, h1, _⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0
      have hc0' := congrArg coordV4 h0
      rw [coordV4_zero, coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0,
        coordV4_mul two_eq_zero_f2_t12 hb0, hcc0] at hc0'
      simp only [mul_zero, zero_add] at hc0'
      have hw : augV4 w = 0 := by
        by_contra hw0
        have hw1 : augV4 w = 1 := (f2_cases_t12 _).resolve_left hw0
        rw [hw1, one_mul, one_mul] at hc0'
        exact hcb0 (Prod.ext (congrArg Prod.fst hc0').symm (congrArg Prod.snd hc0').symm)
      have hc1' := congrArg coordV4 h1
      rw [coordV4_pi0_sVec, coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0,
        coordV4_mul two_eq_zero_f2_t12 ha0, hcc0, hw] at hc1'
      simp only [mul_zero, zero_mul, add_zero] at hc1'
      exact hcb0 hc1'
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have h1 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg b))) 0
      have h2 := hammingNorm_sVec_le s' k
      omega

/-- Subcase 5c of Theorem B1: both `pi0 b, pi0 c` have nonzero coordinates in `m₀ / (J₀)`, and
both `pi1 b, pi1 c` have single nonzero directions `vb ≠ coordV4 (pi0 b)`,
`vc ≠ coordV4 (pi0 c)`. -/
private theorem zDistance_le_four_of_both_single_dir {a b c : V4Z3 → F2}
    (hmul2 : ∀ x y : F2, x * y = 0 → x = 0 ∨ y = 0)
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    (hb1 : augV4 (pi1 (toAlg b)) = 0) (hc1 : augV4 (pi1 (toAlg c)) = 0)
    (hcb0 : coordV4 (pi0 (toAlg b)) ≠ (0, 0)) (hcc0 : coordV4 (pi0 (toAlg c)) ≠ (0, 0))
    {vb vc : V4} {α β α' β' : F4}
    (hvb : vb ≠ (0, 0)) (hvc : vc ≠ (0, 0)) (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hvbeq : vb ≠ coordV4 (pi0 (toAlg b))) (hvceq : vc ≠ coordV4 (pi0 (toAlg c)))
    (hb1_eq : pi1 (toAlg b) = α • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vb 1) + β • socleV4 F4)
    (hc1_eq : pi1 (toAlg c) = α' • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vc 1) + β' • socleV4 F4) :
    (groupCode a b c).zDistance ≤ 4 := by
  by_cases hbc_eq : coordV4 (pi0 (toAlg b)) = coordV4 (pi0 (toAlg c))
  · by_cases hvbc : vb = vc
    · subst hvbc
      exact zDistance_le_four_family_F1 ha0 hb0 hc0 hvb hα hα' hcb0 hbc_eq hvbeq hb1_eq hc1_eq
    · -- Subcase 5c.ii (vb ≠ vc): q1 = sVec vb 0, q2 = sVec vc 0!
      refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec vb 0) (q2 := sVec vc 0)
        ?_ ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 (augV4_pi0_sVec vb 0),
          mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 (augV4_pi0_sVec vc 0),
          coordV4_pi0_sVec, coordV4_pi0_sVec]
        have hd1 : det2 (coordV4 (pi0 (toAlg b))) vb = 1 :=
          (f2_cases_t12 _).resolve_left ((det2_f2_ne_zero_iff hcb0 hvb).2 (Ne.symm hvbeq))
        have hd2 : det2 (coordV4 (pi0 (toAlg c))) vc = 1 :=
          (f2_cases_t12 _).resolve_left ((det2_f2_ne_zero_iff hcc0 hvc).2 (Ne.symm hvceq))
        rw [hd1, hd2, one_smul]; exact add_self_alg_f2_v4 _
      · simp only [map_zero, mul_zero, zero_add]
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1 (augV4_pi1_sVec vb 0),
          mul_eq_det_smul_socleV4 two_eq_zero_f4 hc1 (augV4_pi1_sVec vc 0),
          hb1_eq, hc1_eq, coordV4_single_dir_f4, coordV4_single_dir_f4,
          coordV4_pi1_sVec, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : ∀ (v : V4) (c : F4), det2 (c * f2ToF4 v.1, c * f2ToF4 v.2)
            (f2ToF4 v.1 * 1, f2ToF4 v.2 * 1) = 0 := fun v c => by
          dsimp only [det2]; rw [mul_one, mul_one]
          calc c * f2ToF4 v.1 * f2ToF4 v.2 + c * f2ToF4 v.2 * f2ToF4 v.1
              = c * f2ToF4 v.1 * f2ToF4 v.2 + c * f2ToF4 v.1 * f2ToF4 v.2 := by ring
            _ = 0 := add_self_k two_eq_zero_f4 _
        rw [hd0, hd0, zero_smul, add_zero]
      · -- On `im H_Z^T`, `coord b0 = coord c0 ≠ 0` and `z0 = 0` force `coord z1 = coord z2`.
        obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        simp only [map_zero] at h0
        have hc0' := congrArg coordV4 h0
        rw [coordV4_zero, coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0,
          coordV4_mul two_eq_zero_f2_t12 hb0, ← hbc_eq] at hc0'
        have huw : augV4 u = augV4 w := by
          rcases f2_cases_t12 (augV4 u) with hu | hu <;>
          rcases f2_cases_t12 (augV4 w) with hw | hw
          · rw [hu, hw]
          · rw [hu, hw] at hc0'; simp only [zero_mul, one_mul, zero_add] at hc0'
            exact absurd (Prod.ext (congrArg Prod.fst hc0').symm (congrArg Prod.snd hc0').symm) hcb0
          · rw [hu, hw] at hc0'; simp only [zero_mul, one_mul, add_zero] at hc0'
            exact absurd (Prod.ext (congrArg Prod.fst hc0').symm (congrArg Prod.snd hc0').symm) hcb0
          · rw [hu, hw]
        have hc1' := congrArg coordV4 h1
        have hc2' := congrArg coordV4 h2
        rw [coordV4_pi0_sVec, coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0,
          coordV4_mul two_eq_zero_f2_t12 ha0, ← hbc_eq] at hc1'
        rw [coordV4_pi0_sVec, coordV4_add, coordV4_mul two_eq_zero_f2_t12 ha0,
          coordV4_mul two_eq_zero_f2_t12 hb0, huw] at hc2'
        apply hvbc
        rw [hc1', hc2']
        ext <;> exact add_comm _ _
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        have h1 := hammingNorm_sVec_le vb 0
        have h2 := hammingNorm_sVec_le vc 0
        omega
  · -- Subcase 5c.i: `coordV4 (pi0 b) ≠ coordV4 (pi0 c)`.
    obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hα hα'
    refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec (coordV4 (pi0 (toAlg b))) 0)
      (q2 := sVec (coordV4 (pi0 (toAlg c))) k) ?_ ?_ (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 (augV4_pi0_sVec _ 0),
        mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 (augV4_pi0_sVec _ k),
        coordV4_pi0_sVec, coordV4_pi0_sVec, det2_self two_eq_zero_f2_t12,
        det2_self two_eq_zero_f2_t12, zero_smul, add_zero]
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1 (augV4_pi1_sVec _ 0),
        mul_eq_det_smul_socleV4 two_eq_zero_f4 hc1 (augV4_pi1_sVec _ k),
        hb1_eq, hc1_eq, coordV4_single_dir_f4, coordV4_single_dir_f4,
        coordV4_pi1_sVec, coordV4_pi1_sVec, omegaPow_zero, ← add_smul]
      have hd1 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
          (f2ToF4 (coordV4 (pi0 (toAlg b))).1 * 1, f2ToF4 (coordV4 (pi0 (toAlg b))).2 * 1) = α := by
        have h1 := det2_f4_of_v4 hvb hcb0 hvbeq
        dsimp only [det2] at h1 ⊢
        calc α * f2ToF4 vb.1 * (f2ToF4 (coordV4 (pi0 (toAlg b))).2 * 1) +
              α * f2ToF4 vb.2 * (f2ToF4 (coordV4 (pi0 (toAlg b))).1 * 1)
            = α * (f2ToF4 vb.1 * f2ToF4 (coordV4 (pi0 (toAlg b))).2 +
                f2ToF4 vb.2 * f2ToF4 (coordV4 (pi0 (toAlg b))).1) := by ring
          _ = α * 1 := by rw [h1]
          _ = α := mul_one α
      have hd2 : det2 (α' * f2ToF4 vc.1, α' * f2ToF4 vc.2)
          (f2ToF4 (coordV4 (pi0 (toAlg c))).1 * omegaPow k,
           f2ToF4 (coordV4 (pi0 (toAlg c))).2 * omegaPow k) = α' * omegaPow k := by
        have h1 := det2_f4_of_v4 hvc hcc0 hvceq
        dsimp only [det2] at h1 ⊢
        calc α' * f2ToF4 vc.1 * (f2ToF4 (coordV4 (pi0 (toAlg c))).2 * omegaPow k) +
              α' * f2ToF4 vc.2 * (f2ToF4 (coordV4 (pi0 (toAlg c))).1 * omegaPow k)
            = α' * omegaPow k * (f2ToF4 vc.1 * f2ToF4 (coordV4 (pi0 (toAlg c))).2 +
                f2ToF4 vc.2 * f2ToF4 (coordV4 (pi0 (toAlg c))).1) := by ring
          _ = α' * omegaPow k * 1 := by rw [h1]
          _ = α' * omegaPow k := mul_one _
      rw [hd1, hd2, hk, zero_smul]
    · -- On im H_Z^T(F2[V4]), det2(coord b0, coord c0) ≠ 0 and z0 = 0 forces aug u = aug w = 0!
      obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0
      have hdet_bc : det2 (coordV4 (pi0 (toAlg c))) (coordV4 (pi0 (toAlg b))) ≠ 0 :=
        (det2_f2_ne_zero_iff hcc0 hcb0).2 (Ne.symm hbc_eq)
      obtain ⟨l, hl1, _⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f2_t12 hmul2
        hc0 hb0 ha0 hdet_bc ⟨u, w, v, h2, h1.trans (add_comm _ _), h0⟩
      rw [coordV4_pi0_sVec] at hl1
      rcases f2_cases_t12 l with rfl | rfl
      · simp only [zero_mul] at hl1; exact hcc0 hl1
      · simp only [one_mul] at hl1; exact hbc_eq hl1.symm
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have h1 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg b))) 0
      have h2 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg c))) k
      omega

/-- **Theorem B1 (`e₀`-non-principal and `b₁, c₁ ∈ m₁` ⇒ `d_Z ≤ 4`)**: on `V₄ × ℤ₃`, whenever the
`𝔽₂[V₄]` projection is non-principal and `augV4 (pi1 b) = augV4 (pi1 c) = 0` (with `pi1 a`
arbitrary), `(groupCode a b c).zDistance ≤ 4`. -/
private theorem zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc {a b c : V4Z3 → F2}
    (hnotP0 : ¬ IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg b)) (pi0 (toAlg c)))
    (hb1 : augV4 (pi1 (toAlg b)) = 0) (hc1 : augV4 (pi1 (toAlg c)) = 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hunit2 : ∀ r : AddMonoidAlgebra F2 V4, augV4 r ≠ 0 → ∃ ri, r * ri = 1 :=
    fun r hr => ⟨r, mul_inv_v4_f2 hr⟩
  have hinv2 : ∀ c : F2, c ≠ 0 → ∃ d : F2, c * d = 1 := fun c hc =>
    ⟨1, by rw [(f2_cases_t12 c).resolve_left hc, mul_one]⟩
  have hmul2 : ∀ x y : F2, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => by
    rcases f2_cases_t12 x with rfl | rfl
    · exact Or.inl rfl
    · rw [one_mul] at h; exact Or.inr h
  obtain ⟨ha0, hb0, hc0, hdet0⟩ :=
    augV4_zero_and_exists_det_ne_zero_of_not_isPrincipalTriple_v4
      two_eq_zero_f2_t12 hmul2 hinv2 hunit2 hnotP0
  -- Case 1: pi0 b = 0 or pi0 c = 0 ⇒ e0Vec (wt ≤ 3, augV4 = 1 ⇒ Rule 1!).
  by_cases hb0z : pi0 (toAlg b) = 0
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := e0Vec) (q2 := 0)
      (by simp [hb0z]) (by simp [pi1_e0Vec]) (fun hmem => ?_) ?_
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
      rw [pi0_e0Vec, AddMonoidAlgebra.one_def, augV4_single] at haug
      exact one_ne_zero haug.2.1
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have he := hammingNorm_e0Vec_le; omega
  by_cases hc0z : pi0 (toAlg c) = 0
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := 0) (q2 := e0Vec)
      (by simp [hc0z]) (by simp [pi1_e0Vec]) (fun hmem => ?_) ?_
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
      rw [pi0_e0Vec, AddMonoidAlgebra.one_def, augV4_single] at haug
      exact one_ne_zero haug.2.2
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have he := hammingNorm_e0Vec_le; omega
  -- Helper: single-block witness on block 2 via Rule 3.
  have hsingle2 : coordV4 (pi0 (toAlg c)) ≠ (0, 0) →
      (∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧ augV4 (pi0 (toAlg q)) = 0 ∧
        coordV4 (pi0 (toAlg q)) = coordV4 (pi0 (toAlg c)) ∧
        pi1 (toAlg c) * pi1 (toAlg q) = 0) →
      (groupCode a b c).zDistance ≤ 4 := by
    intro hcc ⟨q, hwt, hq0a, hq0c, hq1⟩
    refine zDistance_le_of_witness_v4z3 (q0 := 0) (q1 := 0) (q2 := q) ?_ (by simp [hq1])
      (fun hmem => ?_) (by simpa [hammingNorm] using hwt)
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 hq0a, hq0c, det2_self two_eq_zero_f2_t12,
        zero_smul]
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0 h1
      exact not_im_hZ_v4_block_two_of_coord_eq two_eq_zero_f2_t12 hmul2 ha0 hb0 hc0 hdet0
        hcc hq0c ⟨u, v, w, h0, h1, h2⟩
  -- Helper: single-block witness on block 1 via swap12 + Rule 3.
  have hsingle1 : coordV4 (pi0 (toAlg b)) ≠ (0, 0) →
      (∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧ augV4 (pi0 (toAlg q)) = 0 ∧
        coordV4 (pi0 (toAlg q)) = coordV4 (pi0 (toAlg b)) ∧
        pi1 (toAlg b) * pi1 (toAlg q) = 0) →
      (groupCode a b c).zDistance ≤ 4 := by
    intro hcb ⟨q, hwt, hq0a, hq0c, hq1⟩
    rw [← zDistance_swap12]
    refine zDistance_le_of_witness_v4z3 (q0 := 0) (q1 := 0) (q2 := q) ?_ (by simp [hq1])
      (fun hmem => ?_) (by simpa [hammingNorm] using hwt)
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 hq0a, hq0c, det2_self two_eq_zero_f2_t12,
        zero_smul]
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0 h1
      have hdet0' : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg c))) (coordV4 (pi0 (toAlg b))) ≠ 0 := by
        rcases hdet0 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (by rw [det2_comm]; exact h))
      exact not_im_hZ_v4_block_two_of_coord_eq two_eq_zero_f2_t12 hmul2 ha0 hc0 hb0 hdet0'
        hcb hq0c ⟨u, v, w, h0, h1, h2⟩
  -- Case split on coordV4 (pi0 c) = 0 and coordV4 (pi0 b) = 0!
  by_cases hcc0 : coordV4 (pi0 (toAlg c)) = (0, 0)
  · have hdet_ab : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 := by
      rcases hdet0 with h | h | h
      · exact h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
    have hcb0 : coordV4 (pi0 (toAlg b)) ≠ (0, 0) := fun h => by
      rw [h, det2, mul_zero, mul_zero, add_zero] at hdet_ab; exact hdet_ab rfl
    rcases m1_ann_or_single_dir hb1 with hall | ⟨vb, α, β, hvb, hα, hb1_eq⟩
    · exact hsingle1 hcb0 (hall _ hcb0)
    · by_cases hveq : vb = coordV4 (pi0 (toAlg b))
      · refine hsingle1 hcb0 ⟨sVec vb 0, (hammingNorm_sVec_le vb 0).trans (by omega),
          augV4_pi0_sVec vb 0, by rw [coordV4_pi0_sVec, hveq], ?_⟩
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1 (augV4_pi1_sVec vb 0), hb1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
            (f2ToF4 vb.1 * 1, f2ToF4 vb.2 * 1) = 0 := by
          dsimp only [det2]; rw [mul_one, mul_one]
          calc α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.2 * f2ToF4 vb.1
              = α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.1 * f2ToF4 vb.2 := by ring
            _ = 0 := add_self_k two_eq_zero_f4 _
        rw [hd0, zero_smul]
      · exact zDistance_le_four_c0_socle ha0 hb0 hc0 hc0z hcc0 hdet_ab hc1 hvb hα hveq hb1_eq
  by_cases hcb0 : coordV4 (pi0 (toAlg b)) = (0, 0)
  · rw [← zDistance_swap12]
    have hdet_ac : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 := by
      rcases hdet0 with h | h | h
      · rw [hcb0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
      · exact h
      · rw [hcb0, det2, zero_mul, zero_mul, add_zero] at h; exact absurd rfl h
    rcases m1_ann_or_single_dir hc1 with hall | ⟨vc, α, β, hvc, hα, hc1_eq⟩
    · rw [zDistance_swap12]; exact hsingle2 hcc0 (hall _ hcc0)
    · by_cases hveq : vc = coordV4 (pi0 (toAlg c))
      · rw [zDistance_swap12]
        refine hsingle2 hcc0 ⟨sVec vc 0, (hammingNorm_sVec_le vc 0).trans (by omega),
          augV4_pi0_sVec vc 0, by rw [coordV4_pi0_sVec, hveq], ?_⟩
        rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hc1 (augV4_pi1_sVec vc 0), hc1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : det2 (α * f2ToF4 vc.1, α * f2ToF4 vc.2)
            (f2ToF4 vc.1 * 1, f2ToF4 vc.2 * 1) = 0 := by
          dsimp only [det2]; rw [mul_one, mul_one]
          calc α * f2ToF4 vc.1 * f2ToF4 vc.2 + α * f2ToF4 vc.2 * f2ToF4 vc.1
              = α * f2ToF4 vc.1 * f2ToF4 vc.2 + α * f2ToF4 vc.1 * f2ToF4 vc.2 := by ring
            _ = 0 := add_self_k two_eq_zero_f4 _
        rw [hd0, zero_smul]
      · exact zDistance_le_four_c0_socle ha0 hc0 hb0 hb0z hcb0 hdet_ac hb1 hvc hα hveq hc1_eq
  -- Both coordV4 (pi0 b) ≠ (0, 0) and coordV4 (pi0 c) ≠ (0, 0)!
  rcases m1_ann_or_single_dir hb1 with hall | ⟨vb, α, β, hvb, hα, hb1_eq⟩
  · exact hsingle1 hcb0 (hall _ hcb0)
  rcases m1_ann_or_single_dir hc1 with hall | ⟨vc, α', β', hvc, hα', hc1_eq⟩
  · exact hsingle2 hcc0 (hall _ hcc0)
  by_cases hvbeq : vb = coordV4 (pi0 (toAlg b))
  · refine hsingle1 hcb0 ⟨sVec vb 0, (hammingNorm_sVec_le vb 0).trans (by omega),
      augV4_pi0_sVec vb 0, by rw [coordV4_pi0_sVec, hvbeq], ?_⟩
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hb1 (augV4_pi1_sVec vb 0), hb1_eq,
      coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
    have hd0 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
        (f2ToF4 vb.1 * 1, f2ToF4 vb.2 * 1) = 0 := by
      dsimp only [det2]; rw [mul_one, mul_one]
      calc α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.2 * f2ToF4 vb.1
          = α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.1 * f2ToF4 vb.2 := by ring
        _ = 0 := add_self_k two_eq_zero_f4 _
    rw [hd0, zero_smul]
  by_cases hvceq : vc = coordV4 (pi0 (toAlg c))
  · refine hsingle2 hcc0 ⟨sVec vc 0, (hammingNorm_sVec_le vc 0).trans (by omega),
      augV4_pi0_sVec vc 0, by rw [coordV4_pi0_sVec, hvceq], ?_⟩
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f4 hc1 (augV4_pi1_sVec vc 0), hc1_eq,
      coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
    have hd0 : det2 (α' * f2ToF4 vc.1, α' * f2ToF4 vc.2)
        (f2ToF4 vc.1 * 1, f2ToF4 vc.2 * 1) = 0 := by
      dsimp only [det2]; rw [mul_one, mul_one]
      calc α' * f2ToF4 vc.1 * f2ToF4 vc.2 + α' * f2ToF4 vc.2 * f2ToF4 vc.1
          = α' * f2ToF4 vc.1 * f2ToF4 vc.2 + α' * f2ToF4 vc.1 * f2ToF4 vc.2 := by ring
        _ = 0 := add_self_k two_eq_zero_f4 _
    rw [hd0, zero_smul]
  exact zDistance_le_four_of_both_single_dir hmul2 ha0 hb0 hc0 hb1 hc1 hcb0 hcc0
    hvb hvc hα hα' hvbeq hvceq hb1_eq hc1_eq

end TheoremB1

/-! ### Part 6: Theorem B2 (`e₀`-non-principal, `a₁, b₁` units ⇒ `d_Z ≤ d_X`) and `V₄ × ℤ₃` -/

section TheoremB2

private def tShift (k : ZMod 3) (f : V4Z3 → F2) : V4Z3 → F2 :=
  fun p => f (p.1, p.2 - k)

private theorem hammingNorm_tShift (k : ZMod 3) (f : V4Z3 → F2) :
    hammingNorm (tShift k f) = hammingNorm f := by
  rw [hammingNorm, hammingNorm]
  refine Finset.card_bij (fun p _ => (p.1, p.2 - k)) ?_ ?_ ?_
  · intro p hp; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
  · intro p1 _ p2 _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (sub_left_inj.1 h2)
  · intro q hq
    refine ⟨(q.1, q.2 + k), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change f (q.1, q.2 + k - k) ≠ 0
      rw [add_sub_cancel_right]
      exact (Finset.mem_filter.1 hq).2
    · exact Prod.ext rfl (add_sub_cancel_right q.2 k)

private theorem pi0_tShift (k : ZMod 3) (f : V4Z3 → F2) :
    pi0 (toAlg (tShift k f)) = pi0 (toAlg f) := by
  ext v
  rw [coeff_pi0_toAlg, coeff_pi0_toAlg]
  dsimp only [tShift]
  rcases zmod3_cases k with rfl | rfl | rfl
  · simp only [sub_zero]
  · rw [show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
      show (2 : ZMod 3) - 1 = 1 by decide]; abel
  · rw [show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
      show (2 : ZMod 3) - 2 = 0 by decide]; abel

private theorem pi1_tShift (k : ZMod 3) (f : V4Z3 → F2) :
    pi1 (toAlg (tShift k f)) = omegaPow k • pi1 (toAlg f) := by
  ext v
  rw [coeff_smul_apply, coeff_pi1_toAlg, coeff_pi1_toAlg]
  dsimp only [tShift]
  rcases zmod3_cases k with rfl | rfl | rfl
  · simp only [sub_zero, omegaPow_zero, one_mul]
  · rw [show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
      show (2 : ZMod 3) - 1 = 1 by decide, show omegaPow 1 = F4.w from rfl]
    have hw2 : F4.w * F4.w = F4.w2 := rfl
    have hw3 : F4.w * F4.w2 = 1 := rfl
    rw [mul_add, mul_add, mul_left_comm F4.w _ F4.w, hw2, mul_left_comm F4.w _ F4.w2, hw3, mul_one]
    ring
  · rw [show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
      show (2 : ZMod 3) - 2 = 0 by decide, show omegaPow 2 = F4.w2 from rfl]
    have hw22 : F4.w2 * F4.w2 = F4.w := rfl
    have hw21 : F4.w2 * F4.w = 1 := rfl
    rw [mul_add, mul_add, mul_left_comm F4.w2 _ F4.w, hw21, mul_one,
      mul_left_comm F4.w2 _ F4.w2, hw22]
    ring

private theorem three_dvd_hammingNorm_of_pi1_eq_zero {f : V4Z3 → F2}
    (h : pi1 (toAlg f) = 0) : 3 ∣ hammingNorm f := by
  have hfib : ∀ v : V4, f (v, 0) = f (v, 1) ∧ f (v, 1) = f (v, 2) := fun v => by
    have hv := congrArg (fun x => x.coeff v) h
    rw [coeff_pi1_toAlg, AddMonoidAlgebra.coeff_zero] at hv
    have haux : ∀ a0 a1 a2 : F2,
        f2ToF4 a0 + f2ToF4 a1 * F4.w + f2ToF4 a2 * F4.w2 = 0 → a0 = a1 ∧ a1 = a2 := by
      decide
    exact haux _ _ _ hv
  have hcard : hammingNorm f = ∑ v : V4, (if f (v, 0) = 0 then 0 else 3) := by
    rw [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_zmod3]
    obtain ⟨h01, h12⟩ := hfib v
    rw [← h12, ← h01]
    rcases f2_cases_t12 (f (v, 0)) with hf | hf <;> simp [hf]
  rw [hcard]
  refine ⟨∑ v : V4, (if f (v, 0) = 0 then 0 else 1), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega

private theorem augAlg_eq_augV4_pi0 (f : V4Z3 → F2) :
    augAlg (toAlg f) = augV4 (pi0 (toAlg f)) := by
  dsimp only [augAlg, augV4]
  simp_rw [coeff_toAlg, coeff_pi0_toAlg]
  rw [Fintype.sum_prod_type, sum_v4]
  simp_rw [sum_zmod3]

private theorem odd_hammingNorm_iff_augV4_pi0 (f : V4Z3 → F2) :
    Odd (hammingNorm f) ↔ augV4 (pi0 (toAlg f)) = 1 := by
  rw [← sum_eq_one_iff_odd_hammingNorm, ← augAlg_eq_augV4_pi0]
  dsimp only [augAlg]; simp_rw [coeff_toAlg]

private theorem eq_ptVec_add_ptVec_of_hammingNorm_two {f : V4Z3 → F2}
    (h2 : hammingNorm f = 2) :
    ∃ p1 p2 : V4Z3, p1 ≠ p2 ∧ f = ptVec p1.1 p1.2 + ptVec p2.1 p2.2 := by
  rw [hammingNorm, Finset.card_eq_two] at h2
  obtain ⟨p1, p2, hne, hset⟩ := h2
  refine ⟨p1, p2, hne, ?_⟩
  ext p
  simp only [Pi.add_apply, ptVec]
  have hmem : p ∈ (Finset.univ.filter fun q : V4Z3 => f q ≠ 0) ↔ p = p1 ∨ p = p2 := by
    rw [hset, Finset.mem_insert, Finset.mem_singleton]
  rw [Finset.mem_filter] at hmem
  by_cases hp1 : p = p1
  · subst hp1
    have hf1 : f p = 1 := (f2_cases_t12 (f p)).resolve_left (hmem.2 (Or.inl rfl)).2
    simp only [hf1, ↓reduceIte, hne, add_zero]
  · by_cases hp2 : p = p2
    · subst hp2
      have hf2 : f p = 1 := (f2_cases_t12 (f p)).resolve_left (hmem.2 (Or.inr rfl)).2
      simp only [hf2, hp1, ↓reduceIte, zero_add]
    · have hf0 : f p = 0 := by
        by_contra hnz
        rcases hmem.1 ⟨Finset.mem_univ _, hnz⟩ with h | h
        · exact hp1 h
        · exact hp2 h
      simp only [hf0, hp1, hp2, ↓reduceIte, add_zero]

private theorem coordV4_single_add_single_v4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (v1 v2 : V4) (c : K) :
    coordV4 (AddMonoidAlgebra.single v1 c + AddMonoidAlgebra.single v2 c) =
      (if (v1 + v2).1 = 0 then 0 else c, if (v1 + v2).2 = 0 then 0 else c) := by
  rw [coordV4_add]
  rcases v4_cases v1 with rfl | rfl | rfl | rfl <;>
  rcases v4_cases v2 with rfl | rfl | rfl | rfl <;>
    simp only [coordV4_single_00, coordV4_single_10, coordV4_single_01, coordV4_single_11,
      add_zero, zero_add, add_self_k h2] <;>
    (ext <;> simp [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (0, 1) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (1, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) by decide])

private theorem hammingNorm_two_pi0_coord {f : V4Z3 → F2} (h2 : hammingNorm f = 2)
    (h0ne : pi0 (toAlg f) ≠ 0) :
    augV4 (pi0 (toAlg f)) = 0 ∧ coordV4 (pi0 (toAlg f)) ≠ (0, 0) := by
  obtain ⟨p1, p2, hne, rfl⟩ := eq_ptVec_add_ptVec_of_hammingNorm_two h2
  have hpi0 : pi0 (toAlg (ptVec p1.1 p1.2 + ptVec p2.1 p2.2)) =
      AddMonoidAlgebra.single p1.1 1 + AddMonoidAlgebra.single p2.1 1 := by
    simp only [map_add, pi0_ptVec]
  rw [hpi0] at h0ne ⊢
  refine ⟨by rw [augV4_add, augV4_single, augV4_single]; decide, ?_⟩
  have hvne : p1.1 ≠ p2.1 := fun heq => h0ne (by rw [heq]; exact add_self_alg_f2_v4 _)
  rw [coordV4_single_add_single_v4 two_eq_zero_f2_t12]
  intro hc
  have h1 : (p1.1 + p2.1).1 = 0 := by
    have := congrArg Prod.fst hc; dsimp only at this
    rcases f2_cases_t12 (p1.1 + p2.1).1 with h | h
    · exact h
    · simp only [h, one_ne_zero, ↓reduceIte] at this
  have h2' : (p1.1 + p2.1).2 = 0 := by
    have := congrArg Prod.snd hc; dsimp only at this
    rcases f2_cases_t12 (p1.1 + p2.1).2 with h | h
    · exact h
    · simp only [h, one_ne_zero, ↓reduceIte] at this
  apply hvne
  have hsum : p1.1 + p2.1 = 0 := Prod.ext h1 h2'
  calc p1.1 = p1.1 + (p2.1 + p2.1) := by rw [v4_add_self, add_zero]
    _ = (p1.1 + p2.1) + p2.1 := by abel
    _ = p2.1 := by rw [hsum, zero_add]

private theorem hammingNorm_two_aug1_zero_coord {f : V4Z3 → F2} (h2 : hammingNorm f = 2)
    (h1z : augV4 (pi1 (toAlg f)) = 0) :
    ∃ (d : V4) (t : ZMod 3), d ≠ (0, 0) ∧
      coordV4 (pi0 (toAlg f)) = d ∧
      coordV4 (pi1 (toAlg f)) = (f2ToF4 d.1 * omegaPow t, f2ToF4 d.2 * omegaPow t) := by
  obtain ⟨p1, p2, hne, rfl⟩ := eq_ptVec_add_ptVec_of_hammingNorm_two h2
  have hpi1 : pi1 (toAlg (ptVec p1.1 p1.2 + ptVec p2.1 p2.2)) =
      AddMonoidAlgebra.single p1.1 (omegaPow p1.2) +
      AddMonoidAlgebra.single p2.1 (omegaPow p2.2) := by
    simp only [map_add, pi1_ptVec]
  rw [hpi1, augV4_add, augV4_single, augV4_single] at h1z
  have ht : p1.2 = p2.2 := by
    have haux : ∀ t1 t2 : ZMod 3, omegaPow t1 + omegaPow t2 = 0 → t1 = t2 := by decide
    exact haux p1.2 p2.2 h1z
  have hvne : p1.1 ≠ p2.1 := fun heq => hne (Prod.ext heq ht)
  have hd : p1.1 + p2.1 ≠ (0, 0) := fun h0 => hvne (by
    calc p1.1 = p1.1 + (p2.1 + p2.1) := by rw [v4_add_self, add_zero]
      _ = (p1.1 + p2.1) + p2.1 := by abel
      _ = p2.1 := by rw [h0, v4_zero_add])
  refine ⟨p1.1 + p2.1, p1.2, hd, ?_, ?_⟩
  · rw [map_add, map_add, pi0_ptVec, pi0_ptVec,
      coordV4_single_add_single_v4 two_eq_zero_f2_t12]
    ext
    · rcases f2_cases_t12 (p1.1 + p2.1).1 with h | h <;> simp [h]
    · rcases f2_cases_t12 (p1.1 + p2.1).2 with h | h <;> simp [h]
  · rw [hpi1, ← ht, coordV4_single_add_single_v4 two_eq_zero_f4]
    ext
    · rcases f2_cases_t12 (p1.1 + p2.1).1 with h | h <;>
        simp [h, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl]
    · rcases f2_cases_t12 (p1.1 + p2.1).2 with h | h <;>
        simp [h, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl]

/-- Helper 1 for `d_X = 4` in Theorem B2: refutes `coordV4 (pi0 u) = coordV4 (pi0 v) ≠ (0, 0)`
when `x = (u, v, 0) ∈ ker H_Z` has `zOfX x 2 ∈ C_Z` and `zOfX x 0 ∈ C_Z`. -/
private theorem contradiction_of_same_dir_v4 {a b c u v : V4Z3 → F2}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hu0 : augV4 (pi0 (toAlg u)) = 0) (hv0 : augV4 (pi0 (toAlg v)) = 0)
    (hcu : pi0 (toAlg c) * pi0 (toAlg u) = 0)
    (hbuav : pi0 (toAlg b) * pi0 (toAlg u) + pi0 (toAlg a) * pi0 (toAlg v) = 0)
    (hd_ne : coordV4 (pi0 (toAlg u)) ≠ (0, 0))
    (hd_eq : coordV4 (pi0 (toAlg u)) = coordV4 (pi0 (toAlg v)))
    (hz2 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hz0 : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q) : False := by
  let d := coordV4 (pi0 (toAlg u))
  -- From c0 * u0 = 0: coord c0 ∈ {0, d}!
  have hc_sub : coordV4 (pi0 (toAlg c)) = (0, 0) ∨ coordV4 (pi0 (toAlg c)) = d := by
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 hu0] at hcu
    have hdetc : det2 (coordV4 (pi0 (toAlg c))) d = 0 := by
      have h1 := congrArg (fun r => r.coeff (0, 0)) hcu
      rw [coeff_smul_apply, coeff_socleV4, mul_one, AddMonoidAlgebra.coeff_zero] at h1
      exact h1
    by_cases hcc : coordV4 (pi0 (toAlg c)) = (0, 0)
    · exact Or.inl hcc
    · right
      by_contra hne
      exact ((det2_f2_ne_zero_iff hcc hd_ne).2 hne) hdetc
  -- From b0 * u0 + a0 * v0 = 0: det2(coord a0 + coord b0, d) = 0, so coord a0 + coord b0 ∈ {0, d}!
  have hab_sub : (coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg b))) ∨
      (coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b)) = d) := by
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 hu0,
      mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 ha0 hv0, ← hd_eq, ← add_smul] at hbuav
    have hsum_det : det2 (coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b))) d = 0 := by
      have h1 := congrArg (fun r => r.coeff (0, 0)) hbuav
      rw [coeff_smul_apply, coeff_socleV4, mul_one, AddMonoidAlgebra.coeff_zero] at h1
      dsimp only [det2] at h1 ⊢
      calc ((coordV4 (pi0 (toAlg a))).1 + (coordV4 (pi0 (toAlg b))).1) * d.2 +
            ((coordV4 (pi0 (toAlg a))).2 + (coordV4 (pi0 (toAlg b))).2) * d.1
          = ((coordV4 (pi0 (toAlg b))).1 * d.2 + (coordV4 (pi0 (toAlg b))).2 * d.1) +
              ((coordV4 (pi0 (toAlg a))).1 * d.2 + (coordV4 (pi0 (toAlg a))).2 * d.1) := by ring
        _ = 0 := h1
    by_cases h0 : coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b)) = (0, 0)
    · left
      calc coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg a)) +
            (coordV4 (pi0 (toAlg b)) + coordV4 (pi0 (toAlg b))) := by rw [v4_add_self, add_zero]
        _ = (coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b))) + coordV4 (pi0 (toAlg b)) := by
            abel
        _ = coordV4 (pi0 (toAlg b)) := by rw [h0, v4_zero_add]
    · right
      by_contra hne
      exact ((det2_f2_ne_zero_iff h0 hd_ne).2 hne) hsum_det
  -- Neither `coord a0` nor `coord b0` lies in `{0, d}` (else all three do, contradicting `hdet0`).
  have ha_notin : coordV4 (pi0 (toAlg a)) ≠ (0, 0) ∧ coordV4 (pi0 (toAlg a)) ≠ d := by
    have hnot : ∀ h : coordV4 (pi0 (toAlg a)) = (0, 0) ∨ coordV4 (pi0 (toAlg a)) = d, False := by
      intro ha_in
      have hb_in : coordV4 (pi0 (toAlg b)) = (0, 0) ∨ coordV4 (pi0 (toAlg b)) = d := by
        rcases hab_sub with hab | hab
        · rw [← hab]; exact ha_in
        · rcases ha_in with ha0' | had
          · rw [ha0', v4_zero_add] at hab; exact Or.inr hab
          · rw [had] at hab
            have := congrArg (d + ·) hab
            rw [← add_assoc, v4_add_self, zero_add] at this
            exact Or.inl this
      have hdet_zero : ∀ p q : V4, (p = (0, 0) ∨ p = d) → (q = (0, 0) ∨ q = d) → det2 p q = 0 := by
        rintro p q (rfl | rfl) (rfl | rfl)
        · simp [det2]
        · simp [det2]
        · simp [det2]
        · exact det2_self two_eq_zero_f2_t12 d
      rcases hdet0 with h | h | h
      · exact h (hdet_zero _ _ ha_in hb_in)
      · exact h (hdet_zero _ _ ha_in hc_sub)
      · exact h (hdet_zero _ _ hb_in hc_sub)
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  have hb_notin : coordV4 (pi0 (toAlg b)) ≠ (0, 0) ∧ coordV4 (pi0 (toAlg b)) ≠ d := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hab_sub with hab | hab
      · rw [h] at hab; exact ha_notin.1 hab
      · rw [h, v4_add_zero] at hab; exact ha_notin.2 hab
    · rcases hab_sub with hab | hab
      · rw [h] at hab; exact ha_notin.2 hab
      · rw [h] at hab
        have := congrArg (· + d) hab
        rw [add_assoc, v4_add_self, add_zero] at this
        exact ha_notin.1 this
  -- Use hz2: d = aug p • coord c0 + aug t • coord b0, d = aug q • coord c0 + aug t • coord a0,
  -- 0 = aug p • coord a0 + aug q • coord b0!
  obtain ⟨p, q, t, h0, h1, h2⟩ := hz2
  have hc0' := congrArg coordV4 h0
  have hc1' := congrArg coordV4 h1
  have hc2' := congrArg coordV4 h2
  rw [← hd_eq, coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0,
    coordV4_mul two_eq_zero_f2_t12 hb0] at hc0'
  rw [coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0,
    coordV4_mul two_eq_zero_f2_t12 ha0] at hc1'
  rw [coordV4_zero, coordV4_add, coordV4_mul two_eq_zero_f2_t12 ha0,
    coordV4_mul two_eq_zero_f2_t12 hb0] at hc2'
  have ht0 : augV4 t = 0 := by
    rcases f2_cases_t12 (augV4 t) with ht | ht
    · exact ht
    · rw [ht, one_mul, one_mul] at hc0'
      rcases f2_cases_t12 (augV4 p) with hp | hp
      · rw [hp, zero_mul, zero_mul, zero_add, zero_add] at hc0'
        exact absurd hc0'.symm hb_notin.2
      · rw [hp, one_mul, one_mul] at hc0'
        rcases hc_sub with hc_z | hc_d
        · rw [hc_z] at hc0'; simp only [zero_add] at hc0'; exact absurd hc0'.symm hb_notin.2
        · rw [hc_d] at hc0'
          have hbz : coordV4 (pi0 (toAlg b)) = (0, 0) := by
            ext
            · have := congrArg Prod.fst hc0'; dsimp only at this
              have := congrArg (d.1 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
            · have := congrArg Prod.snd hc0'; dsimp only at this
              have := congrArg (d.2 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
          exact absurd hbz hb_notin.1
  rw [ht0, zero_mul, zero_mul, add_zero, add_zero] at hc0' hc1'
  have hp1 : augV4 p = 1 := by
    rcases f2_cases_t12 (augV4 p) with hp | hp
    · rw [hp, zero_mul, zero_mul] at hc0'; exact absurd hc0' hd_ne
    · exact hp
  have hq1 : augV4 q = 1 := by
    rcases f2_cases_t12 (augV4 q) with hq | hq
    · rw [hq, zero_mul, zero_mul] at hc1'; exact absurd hc1' hd_ne
    · exact hq
  rw [hp1, hq1, one_mul, one_mul, one_mul, one_mul] at hc2'
  have hab_eq : coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg b)) := by
    ext
    · have := congrArg Prod.fst hc2'; dsimp only at this
      have := congrArg (· + (coordV4 (pi0 (toAlg b))).1) this
      rw [zero_add, add_assoc, F2.add_self, add_zero] at this; exact this.symm
    · have := congrArg Prod.snd hc2'; dsimp only at this
      have := congrArg (· + (coordV4 (pi0 (toAlg b))).2) this
      rw [zero_add, add_assoc, F2.add_self, add_zero] at this; exact this.symm
  -- Now hz0 gives d = aug p' • coord a0 + aug q' • coord b0 = (aug p' + aug q') • coord a0!
  obtain ⟨p', q', _, _, _, hz2'⟩ := hz0
  have hcz := congrArg coordV4 hz2'
  rw [← hd_eq, coordV4_add, coordV4_mul two_eq_zero_f2_t12 ha0,
    coordV4_mul two_eq_zero_f2_t12 hb0, ← hab_eq] at hcz
  rcases f2_cases_t12 (augV4 p') with hp' | hp' <;>
  rcases f2_cases_t12 (augV4 q') with hq' | hq'
  · rw [hp', hq'] at hcz; simp only [zero_mul, add_zero] at hcz; exact hd_ne hcz
  · rw [hp', hq'] at hcz; simp only [zero_mul, one_mul, zero_add] at hcz
    exact ha_notin.2 hcz.symm
  · rw [hp', hq'] at hcz; simp only [zero_mul, one_mul, add_zero] at hcz
    exact ha_notin.2 hcz.symm
  · rw [hp', hq'] at hcz; simp only [one_mul, F2.add_self] at hcz; exact hd_ne hcz

/-- Helper 2 for `d_X = 4` in Theorem B2: refutes `pi0 u = 0` and `coordV4 (pi0 v) ≠ (0, 0)`
when `x = (u, v, 0) ∈ ker H_Z` has `zOfX x 0 ∈ C_Z` and `zOfX x 2 ∈ C_Z`. -/
private theorem contradiction_of_pi0_u_zero {a b c v : V4Z3 → F2}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hv0 : augV4 (pi0 (toAlg v)) = 0) (hd_ne : coordV4 (pi0 (toAlg v)) ≠ (0, 0))
    (hav : pi0 (toAlg a) * pi0 (toAlg v) = 0) (hcv : pi0 (toAlg c) * pi0 (toAlg v) = 0)
    (hz0 : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hz2 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q) : False := by
  let d := coordV4 (pi0 (toAlg v))
  have ha_sub : coordV4 (pi0 (toAlg a)) = (0, 0) ∨ coordV4 (pi0 (toAlg a)) = d := by
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 ha0 hv0] at hav
    have h1 := congrArg (fun r => r.coeff (0, 0)) hav
    rw [coeff_smul_apply, coeff_socleV4, mul_one, AddMonoidAlgebra.coeff_zero] at h1
    by_cases hca : coordV4 (pi0 (toAlg a)) = (0, 0)
    · exact Or.inl hca
    · right; by_contra hne; exact ((det2_f2_ne_zero_iff hca hd_ne).2 hne) h1
  have hc_sub : coordV4 (pi0 (toAlg c)) = (0, 0) ∨ coordV4 (pi0 (toAlg c)) = d := by
    rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 hv0] at hcv
    have h1 := congrArg (fun r => r.coeff (0, 0)) hcv
    rw [coeff_smul_apply, coeff_socleV4, mul_one, AddMonoidAlgebra.coeff_zero] at h1
    by_cases hcc : coordV4 (pi0 (toAlg c)) = (0, 0)
    · exact Or.inl hcc
    · right; by_contra hne; exact ((det2_f2_ne_zero_iff hcc hd_ne).2 hne) h1
  have hb_notin : coordV4 (pi0 (toAlg b)) ≠ (0, 0) ∧ coordV4 (pi0 (toAlg b)) ≠ d := by
    have hnot :
        ∀ hb_in : coordV4 (pi0 (toAlg b)) = (0, 0) ∨ coordV4 (pi0 (toAlg b)) = d, False := by
      intro hb_in
      have hdet_zero : ∀ p q : V4, (p = (0, 0) ∨ p = d) → (q = (0, 0) ∨ q = d) → det2 p q = 0 := by
        rintro p q (rfl | rfl) (rfl | rfl)
        · simp [det2]
        · simp [det2]
        · simp [det2]
        · exact det2_self two_eq_zero_f2_t12 d
      rcases hdet0 with h | h | h
      · exact h (hdet_zero _ _ ha_sub hb_in)
      · exact h (hdet_zero _ _ ha_sub hc_sub)
      · exact h (hdet_zero _ _ hb_in hc_sub)
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  -- From hz0: 0 = aug p • coord c0 + aug t • coord b0, d = aug p • coord a0 + aug q • coord b0!
  obtain ⟨p, q, t, h0, _, h2⟩ := hz0
  have hc0' := congrArg coordV4 h0
  have hc2' := congrArg coordV4 h2
  rw [coordV4_zero, coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0,
    coordV4_mul two_eq_zero_f2_t12 hb0] at hc0'
  rw [coordV4_add, coordV4_mul two_eq_zero_f2_t12 ha0,
    coordV4_mul two_eq_zero_f2_t12 hb0] at hc2'
  have hq0 : augV4 q = 0 := by
    rcases f2_cases_t12 (augV4 q) with hq | hq
    · exact hq
    · rw [hq, one_mul, one_mul] at hc2'
      rcases f2_cases_t12 (augV4 p) with hp | hp
      · rw [hp, zero_mul, zero_mul, zero_add, zero_add] at hc2'
        exact absurd hc2'.symm hb_notin.2
      · rw [hp, one_mul, one_mul] at hc2'
        rcases ha_sub with ha_z | ha_d
        · rw [ha_z] at hc2'; simp only [zero_add] at hc2'; exact absurd hc2'.symm hb_notin.2
        · rw [ha_d] at hc2'
          have hbz : coordV4 (pi0 (toAlg b)) = (0, 0) := by
            ext
            · have := congrArg Prod.fst hc2'; dsimp only at this
              have := congrArg (d.1 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
            · have := congrArg Prod.snd hc2'; dsimp only at this
              have := congrArg (d.2 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
          exact absurd hbz hb_notin.1
  rw [hq0, zero_mul, zero_mul, add_zero, add_zero] at hc2'
  have hp1 : augV4 p = 1 := by
    rcases f2_cases_t12 (augV4 p) with hp | hp
    · rw [hp, zero_mul, zero_mul] at hc2'; exact absurd hc2' hd_ne
    · exact hp
  rw [hp1, one_mul, one_mul] at hc0'
  have hcc_z : coordV4 (pi0 (toAlg c)) = (0, 0) := by
    rcases f2_cases_t12 (augV4 t) with ht | ht
    · rw [ht, zero_mul, zero_mul, add_zero, add_zero] at hc0'; exact hc0'.symm
    · rw [ht, one_mul, one_mul] at hc0'
      rcases hc_sub with hc_z | hc_d
      · exact hc_z
      · rw [hc_d] at hc0'
        have hbd : coordV4 (pi0 (toAlg b)) = d := by
          ext
          · have := congrArg Prod.fst hc0'; dsimp only at this
            have := congrArg (d.1 + ·) this
            rw [add_zero, ← add_assoc, F2.add_self, zero_add] at this; exact this.symm
          · have := congrArg Prod.snd hc0'; dsimp only at this
            have := congrArg (d.2 + ·) this
            rw [add_zero, ← add_assoc, F2.add_self, zero_add] at this; exact this.symm
        exact absurd hbd hb_notin.2
  -- Now hz2 gives d = aug p' • coord c0 + aug t' • coord b0 = aug t' • coord b0!
  obtain ⟨_, _, t', h0', _, _⟩ := hz2
  have hc0'' := congrArg coordV4 h0'
  rw [coordV4_add, coordV4_mul two_eq_zero_f2_t12 hc0, coordV4_mul two_eq_zero_f2_t12 hb0,
    hcc_z] at hc0''
  simp only [mul_zero, zero_add] at hc0''
  rcases f2_cases_t12 (augV4 t') with ht' | ht'
  · rw [ht', zero_mul, zero_mul] at hc0''; exact hd_ne hc0''
  · rw [ht', one_mul, one_mul] at hc0''; exact hb_notin.2 hc0''.symm

/-- Helper 3 for `d_X = 4` in Theorem B2: handles the `r`-unit case (`pi1 c = 0`,
`pi1 u = pi1 a * r`, `pi1 v = pi1 b * r`, `pi0 u ≠ 0`, `pi0 v ≠ 0`, `wt u = wt v = 2`). -/
private theorem zDistance_le_four_of_unit_r_v4z3 {a b c u v : V4Z3 → F2}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hc1 : pi1 (toAlg c) = 0)
    {r : AddMonoidAlgebra F4 V4} (hr : augV4 r ≠ 0)
    (hu1 : pi1 (toAlg u) = pi1 (toAlg a) * r) (hv1 : pi1 (toAlg v) = pi1 (toAlg b) * r)
    (hwu : hammingNorm u = 2) (hwv : hammingNorm v = 2)
    (hu0_ne : pi0 (toAlg u) ≠ 0) (hv0_ne : pi0 (toAlg v) ≠ 0)
    (hz2 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hmul2 : ∀ x y : F2, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => by
    rcases f2_cases_t12 x with rfl | rfl
    · exact Or.inl rfl
    · rw [one_mul] at h; exact Or.inr h
  by_cases hc0z : pi0 (toAlg c) = 0
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := 0) (q2 := ptVec (0, 0) 0)
      (by simp [hc0z]) (by simp [hc1]) (fun hmem => ?_) ?_
    · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨p, q, t, h0, h1, h2⟩
      rw [pi0_ptVec, augV4_single] at haug
      exact one_ne_zero haug.2.2
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      rw [h0, hammingNorm_ptVec]; omega
  by_cases hcc0 : coordV4 (pi0 (toAlg c)) ≠ (0, 0)
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := 0)
      (q2 := sVec (coordV4 (pi0 (toAlg c))) 0) ?_ (by simp [hc1]) (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hc0 (augV4_pi0_sVec _ 0), coordV4_pi0_sVec,
        det2_self two_eq_zero_f2_t12, zero_smul]
    · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0 h1
      exact not_im_hZ_v4_block_two_of_coord_eq two_eq_zero_f2_t12 hmul2 ha0 hb0 hc0 hdet0
        hcc0 (coordV4_pi0_sVec _ 0) ⟨p, q, t, h0, h1, h2⟩
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have h2 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg c))) 0
      omega
  · push Not at hcc0
    -- coordV4 (pi0 c) = 0 ⇒ det2 (coord a0, coord b0) ≠ 0!
    have hdet_ab : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 := by
      rcases hdet0 with h | h | h
      · exact h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
    obtain ⟨hu0_aug, hcu0_ne⟩ := hammingNorm_two_pi0_coord hwu hu0_ne
    obtain ⟨hv0_aug, _⟩ := hammingNorm_two_pi0_coord hwv hv0_ne
    obtain ⟨l, hlv, hlu⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f2_t12 hmul2
      ha0 hb0 hc0 hdet_ab hz2
    have hl1 : l = 1 := by
      rcases f2_cases_t12 l with rfl | rfl
      · simp only [zero_mul] at hlu; exact absurd hlu hcu0_ne
      · rfl
    rw [hl1, one_mul, one_mul] at hlv hlu
    -- Now coordV4 (pi0 u) = coordV4 a0 and coordV4 (pi0 v) = coordV4 b0!
    have ha0u0 : pi0 (toAlg a) * pi0 (toAlg u) = 0 := by
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 ha0 hu0_aug, hlu,
        det2_self two_eq_zero_f2_t12, zero_smul]
    have hb0v0 : pi0 (toAlg b) * pi0 (toAlg v) = 0 := by
      rw [mul_eq_det_smul_socleV4 two_eq_zero_f2_t12 hb0 hv0_aug, hlv,
        det2_self two_eq_zero_f2_t12, zero_smul]
    let rinv : AddMonoidAlgebra F4 V4 := augV4 r • r
    have hrinv : r * rinv = 1 := mul_inv_v4_f4 hr
    have ha1_eq : pi1 (toAlg a) = pi1 (toAlg u) * rinv := by
      rw [hu1, mul_assoc, hrinv, mul_one]
    have hb1_eq : pi1 (toAlg b) = pi1 (toAlg v) * rinv := by
      rw [hv1, mul_assoc, hrinv, mul_one]
    by_cases hau1 : augV4 (pi1 (toAlg u)) = 0
    · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := u) (q1 := 0) (q2 := 0)
        (by simp [ha0u0]) ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, add_zero, ha1_eq]
        calc pi1 (toAlg u) * rinv * pi1 (toAlg u)
            = rinv * (pi1 (toAlg u) * pi1 (toAlg u)) := by ring
          _ = rinv * 0 := by rw [mul_self_eq_zero_of_augV4_zero two_eq_zero_f4 hau1]
          _ = 0 := mul_zero _
      · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        simp only [map_zero] at h1 h2
        obtain ⟨l', hl0', hl1'⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f2_t12 hmul2
          ha0 hb0 hc0 hdet_ab ⟨p, q, t, h0, h1, h2⟩
        rw [coordV4_zero] at hl1'
        rcases f2_cases_t12 l' with rfl | rfl
        · simp only [zero_mul] at hl0'; exact hcu0_ne hl0'
        · simp only [one_mul] at hl1'; rw [hlu] at hcu0_ne; exact hcu0_ne hl1'.symm
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        rw [h0, hwu]; omega
    by_cases hbv1 : augV4 (pi1 (toAlg v)) = 0
    · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := v) (q2 := 0)
        (by simp [hb0v0]) ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add, add_zero, hb1_eq]
        calc pi1 (toAlg v) * rinv * pi1 (toAlg v)
            = rinv * (pi1 (toAlg v) * pi1 (toAlg v)) := by ring
          _ = rinv * 0 := by rw [mul_self_eq_zero_of_augV4_zero two_eq_zero_f4 hbv1]
          _ = 0 := mul_zero _
      · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        simp only [map_zero] at h0 h2
        obtain ⟨l', hl0', hl1'⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f2_t12 hmul2
          ha0 hb0 hc0 hdet_ab ⟨p, q, t, h0, h1, h2⟩
        rw [coordV4_zero] at hl0'
        have hcv0_ne : coordV4 (pi0 (toAlg v)) ≠ (0, 0) := (hammingNorm_two_pi0_coord hwv hv0_ne).2
        rcases f2_cases_t12 l' with rfl | rfl
        · simp only [zero_mul] at hl1'; exact hcv0_ne hl1'
        · simp only [one_mul] at hl0'; rw [hlv] at hcv0_ne; exact hcv0_ne hl0'.symm
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        rw [h0, hwv]; omega
    -- Both augV4 (pi1 u) ≠ 0 and augV4 (pi1 v) ≠ 0: pick k with (aug u1)^2 + (aug v1)^2 * ω^k = 0!
    have hsq_u : augV4 (pi1 (toAlg u)) * augV4 (pi1 (toAlg u)) ≠ 0 := fun h =>
      (f4_mul_eq_zero h).elim hau1 hau1
    have hsq_v : augV4 (pi1 (toAlg v)) * augV4 (pi1 (toAlg v)) ≠ 0 := fun h =>
      (f4_mul_eq_zero h).elim hbv1 hbv1
    obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hsq_u hsq_v
    refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := u) (q1 := tShift k v) (q2 := 0)
      ?_ ?_ (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, add_zero, pi0_tShift, ha0u0, hb0v0]
    · simp only [map_zero, mul_zero, add_zero, pi1_tShift, ha1_eq, hb1_eq]
      calc pi1 (toAlg u) * rinv * pi1 (toAlg u) +
            pi1 (toAlg v) * rinv * (omegaPow k • pi1 (toAlg v))
          = rinv * (pi1 (toAlg u) * pi1 (toAlg u)) +
              omegaPow k • (rinv * (pi1 (toAlg v) * pi1 (toAlg v))) := by
            congr 1
            · ring
            · rw [mul_smul_comm (omegaPow k)]; congr 1; ring
        _ = rinv * AddMonoidAlgebra.single (0, 0)
              (augV4 (pi1 (toAlg u)) * augV4 (pi1 (toAlg u))) +
            omegaPow k • (rinv * AddMonoidAlgebra.single (0, 0)
              (augV4 (pi1 (toAlg v)) * augV4 (pi1 (toAlg v)))) := by
            rw [sq_v4 two_eq_zero_f4, sq_v4 two_eq_zero_f4]
        _ = (augV4 (pi1 (toAlg u)) * augV4 (pi1 (toAlg u)) +
              augV4 (pi1 (toAlg v)) * augV4 (pi1 (toAlg v)) * omegaPow k) • rinv := by
            rw [mul_single_zero_v4 rinv, mul_single_zero_v4 rinv, smul_smul (omegaPow k),
              ← add_smul, mul_comm (omegaPow k)]
        _ = 0 := by rw [hk, zero_smul]
    · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero, pi0_tShift] at h1 h2
      obtain ⟨l', hl0', hl1'⟩ := coordV4_of_im_hZ_v4_zero_two two_eq_zero_f2_t12 hmul2
        ha0 hb0 hc0 hdet_ab ⟨p, q, t, h0, h1, h2⟩
      rw [hlu] at hl0'
      rcases f2_cases_t12 l' with rfl | rfl
      · simp only [zero_mul] at hl0'; rw [hlu] at hcu0_ne; exact hcu0_ne hl0'
      · simp only [one_mul] at hl0'
        have hab_c : coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg b)) :=
          Prod.ext (congrArg Prod.fst hl0') (congrArg Prod.snd hl0')
        rw [hab_c, det2_self two_eq_zero_f2_t12] at hdet_ab
        exact hdet_ab rfl
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      rw [h0, hammingNorm_tShift, hwu, hwv]

/-- Subcase `augV4 r = 0` of a weight-`4` `X`-logical in Theorem B2: forces
`coordV4 (pi0 u) = coordV4 (pi0 v) ≠ 0`, yielding a contradiction. -/
private theorem contradiction_of_aug_r_zero_v4z3 {a b c u v : V4Z3 → F2}
    {a1_inv r : AddMonoidAlgebra F4 V4}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hb1 : augV4 (pi1 (toAlg b)) ≠ 0) (ha1_inv : pi1 (toAlg a) * a1_inv = 1)
    (hu1 : pi1 (toAlg u) = pi1 (toAlg a) * r) (hv1 : pi1 (toAlg v) = pi1 (toAlg b) * r)
    (hwu2 : hammingNorm u = 2) (hwv2 : hammingNorm v = 2)
    (hcu0 : pi0 (toAlg c) * pi0 (toAlg u) = 0)
    (hbu0 : pi0 (toAlg b) * pi0 (toAlg u) + pi0 (toAlg a) * pi0 (toAlg v) = 0)
    (hpi0_z0' : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hpi0_z2' : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hr0 : augV4 r = 0) : False := by
  have hu1_aug : augV4 (pi1 (toAlg u)) = 0 := by rw [hu1, augV4_mul, hr0, mul_zero]
  have hv1_aug : augV4 (pi1 (toAlg v)) = 0 := by rw [hv1, augV4_mul, hr0, mul_zero]
  obtain ⟨du, tu, hdu_ne, hdu0, hdu1⟩ := hammingNorm_two_aug1_zero_coord hwu2 hu1_aug
  obtain ⟨dv, tv, hdv_ne, hdv0, hdv1⟩ := hammingNorm_two_aug1_zero_coord hwv2 hv1_aug
  have hba_eq : pi1 (toAlg v) = pi1 (toAlg u) * (pi1 (toAlg b) * a1_inv) := by
    rw [hu1, hv1]
    calc pi1 (toAlg b) * r
        = pi1 (toAlg b) * ((pi1 (toAlg a) * a1_inv) * r) := by rw [ha1_inv, one_mul]
      _ = pi1 (toAlg a) * r * (pi1 (toAlg b) * a1_inv) := by ring
  have hc_rel := congrArg coordV4 hba_eq
  rw [coordV4_mul two_eq_zero_f4 hu1_aug, hdu1, hdv1] at hc_rel
  let s : F4 := augV4 (pi1 (toAlg b) * a1_inv)
  have hs_ne : s ≠ 0 := by
    dsimp only [s]; rw [augV4_mul]
    intro h; rcases f4_mul_eq_zero h with hb0' | ha0'
    · exact hb1 hb0'
    · have h1 := congrArg augV4 ha1_inv
      rw [augV4_mul, ha0', mul_zero, AddMonoidAlgebra.one_def, augV4_single] at h1
      exact (by decide : (0 : F4) ≠ 1) h1
  have hdu_dv : du = dv := by
    by_contra hne
    have hdet1 := det2_f4_of_v4 hdu_ne hdv_ne hne
    have hdet_eq : det2 (f2ToF4 du.1 * omegaPow tu, f2ToF4 du.2 * omegaPow tu)
        (f2ToF4 dv.1 * omegaPow tv, f2ToF4 dv.2 * omegaPow tv) = 0 := by
      rw [hc_rel]; dsimp only [det2]
      calc f2ToF4 du.1 * omegaPow tu * (s * (f2ToF4 du.2 * omegaPow tu)) +
            f2ToF4 du.2 * omegaPow tu * (s * (f2ToF4 du.1 * omegaPow tu))
          = s * (f2ToF4 du.1 * omegaPow tu) * (f2ToF4 du.2 * omegaPow tu) +
              s * (f2ToF4 du.1 * omegaPow tu) * (f2ToF4 du.2 * omegaPow tu) := by ring
        _ = 0 := add_self_k two_eq_zero_f4 _
    have hdet_lhs : det2 (f2ToF4 du.1 * omegaPow tu, f2ToF4 du.2 * omegaPow tu)
        (f2ToF4 dv.1 * omegaPow tv, f2ToF4 dv.2 * omegaPow tv) =
        omegaPow tu * omegaPow tv := by
      dsimp only [det2] at hdet1 ⊢
      calc f2ToF4 du.1 * omegaPow tu * (f2ToF4 dv.2 * omegaPow tv) +
            f2ToF4 du.2 * omegaPow tu * (f2ToF4 dv.1 * omegaPow tv)
          = omegaPow tu * omegaPow tv *
              (f2ToF4 du.1 * f2ToF4 dv.2 + f2ToF4 du.2 * f2ToF4 dv.1) := by ring
        _ = omegaPow tu * omegaPow tv * 1 := by rw [hdet1]
        _ = omegaPow tu * omegaPow tv := mul_one _
    rw [hdet_lhs] at hdet_eq
    rcases f4_mul_eq_zero hdet_eq with h1 | h2
    · exact omegaPow_ne_zero tu h1
    · exact omegaPow_ne_zero tv h2
  have hu0_aug : augV4 (pi0 (toAlg u)) = 0 := by
    rcases f2_cases_t12 (augV4 (pi0 (toAlg u))) with h | h
    · exact h
    · rw [← odd_hammingNorm_iff_augV4_pi0, hwu2] at h
      exact absurd h (by decide : ¬ Odd 2)
  have hv0_aug : augV4 (pi0 (toAlg v)) = 0 := by
    rcases f2_cases_t12 (augV4 (pi0 (toAlg v))) with h | h
    · exact h
    · rw [← odd_hammingNorm_iff_augV4_pi0, hwv2] at h
      exact absurd h (by decide : ¬ Odd 2)
  exact contradiction_of_same_dir_v4 ha0 hb0 hc0 hdet0 hu0_aug hv0_aug hcu0 hbu0
    (by rw [hdu0]; exact hdu_ne) (by rw [hdu0, hdv0, hdu_dv]) hpi0_z2' hpi0_z0'

/-- Subcase `augV4 r ≠ 0` of a weight-`4` `X`-logical in Theorem B2. -/
private theorem zDistance_le_four_of_aug_r_ne_zero_v4z3 {a b c : V4Z3 → F2}
    {x : Fin 3 × V4Z3 → F2} {r : AddMonoidAlgebra F4 V4}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hxNot : x ∉ (groupCode a b c).C_X)
    (hu1 : pi1 (toAlg (blk x 0)) = pi1 (toAlg a) * r)
    (hv1 : pi1 (toAlg (blk x 1)) = pi1 (toAlg b) * r)
    (hw1 : pi1 (toAlg (blk x 2)) = pi1 (toAlg c) * r)
    (hwu2 : hammingNorm (blk x 0) = 2) (hwv2 : hammingNorm (blk x 1) = 2)
    (hww0 : blk x 2 = 0)
    (hcu0 : pi0 (toAlg c) * pi0 (toAlg (blk x 0)) = 0)
    (hcv0 : pi0 (toAlg c) * pi0 (toAlg (blk x 1)) = 0)
    (hbu0 : pi0 (toAlg b) * pi0 (toAlg (blk x 0)) + pi0 (toAlg a) * pi0 (toAlg (blk x 1)) = 0)
    (hpi0_z0' : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg (blk x 1)) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hpi0_z1 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg (blk x 2)) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg (0 : V4Z3 → F2)) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg (blk x 0)) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hpi0_z2' : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg (blk x 1)) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg (blk x 0)) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hr0 : augV4 r ≠ 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hc1_z : pi1 (toAlg c) = 0 := by
    have hw1' : pi1 (toAlg c) * r = 0 := by rw [← hw1, hww0, map_zero, map_zero]
    calc pi1 (toAlg c) = pi1 (toAlg c) * (r * (augV4 r • r)) := by
          rw [mul_inv_v4_f4 hr0, mul_one]
      _ = (pi1 (toAlg c) * r) * (augV4 r • r) := by ring
      _ = 0 := by rw [hw1', zero_mul]
  by_cases hu0z : pi0 (toAlg (blk x 0)) = 0
  · by_cases hv0z : pi0 (toAlg (blk x 1)) = 0
    · exfalso; apply hxNot
      rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
      let μ : V4Z3 → F2 := fun p => (combineAlg 0 r).coeff p
      have hμ : toAlg μ = combineAlg 0 r := by ext p; rw [coeff_toAlg]
      refine ⟨μ, ?_, ?_, ?_⟩
      · apply toAlg.injective; rw [toAlg_circMatrix_mulVec, hμ]
        apply eq_of_pi0_eq_of_pi1_eq
        · rw [map_mul, pi0_combineAlg, mul_zero]; exact hu0z
        · rw [map_mul, pi1_combineAlg]; exact hu1
      · apply toAlg.injective; rw [toAlg_circMatrix_mulVec, hμ]
        apply eq_of_pi0_eq_of_pi1_eq
        · rw [map_mul, pi0_combineAlg, mul_zero]; exact hv0z
        · rw [map_mul, pi1_combineAlg]; exact hv1
      · apply toAlg.injective; rw [toAlg_circMatrix_mulVec, hμ]
        apply eq_of_pi0_eq_of_pi1_eq
        · rw [map_mul, pi0_combineAlg, mul_zero]; rw [hww0, map_zero, map_zero]
        · rw [map_mul, pi1_combineAlg]; exact hw1
    · exfalso
      obtain ⟨hv0_aug, hcv_ne⟩ := hammingNorm_two_pi0_coord hwv2 hv0z
      rw [hu0z, mul_zero, zero_add] at hbu0
      rw [hu0z] at hpi0_z2'
      exact contradiction_of_pi0_u_zero ha0 hb0 hc0 hdet0 hv0_aug hcv_ne hbu0 hcv0
        hpi0_z0' hpi0_z2'
  · by_cases hv0z : pi0 (toAlg (blk x 1)) = 0
    · exfalso
      obtain ⟨hu0_aug, hcu_ne⟩ := hammingNorm_two_pi0_coord hwu2 hu0z
      rw [hv0z, mul_zero, add_zero] at hbu0
      have hpi0_z1' : ∃ p q t : AddMonoidAlgebra F2 V4,
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg a) * t ∧
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg b) * t ∧
          pi0 (toAlg (blk x 0)) = pi0 (toAlg b) * p + pi0 (toAlg a) * q := by
        obtain ⟨p, q, t, h0, h1, h2⟩ := hpi0_z1
        simp only [hww0, map_zero] at h0 h1
        exact ⟨q, p, t, h1, h0, by rw [add_comm]; exact h2⟩
      have hpi0_z2'' : ∃ p q t : AddMonoidAlgebra F2 V4,
          pi0 (toAlg (blk x 0)) = pi0 (toAlg c) * p + pi0 (toAlg a) * t ∧
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg b) * t ∧
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg b) * p + pi0 (toAlg a) * q := by
        obtain ⟨p, q, t, h0, h1, h2⟩ := hpi0_z2'
        rw [hv0z] at h0
        exact ⟨q, p, t, h1, h0, by rw [add_comm]; exact h2⟩
      have hdet0' : det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg a))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 := by
        rcases hdet0 with h | h | h
        · exact Or.inl (by rw [det2_comm]; exact h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact contradiction_of_pi0_u_zero hb0 ha0 hc0 hdet0' hu0_aug hcu_ne hbu0 hcu0
        hpi0_z1' hpi0_z2''
    · exact zDistance_le_four_of_unit_r_v4z3 ha0 hb0 hc0 hdet0 hc1_z hr0 hu1 hv1
        hwu2 hwv2 hu0z hv0z hpi0_z2'

/-- Weight-`4` `X`-logical branch of Theorem B2 when all three `zOfX x j` lie in `C_Z`. -/
private theorem zDistance_le_four_of_weight_four_xLogical_units_pi1_ab {a b c : V4Z3 → F2}
    {x : Fin 3 × V4Z3 → F2}
    (ha0 : augV4 (pi0 (toAlg a)) = 0) (hb0 : augV4 (pi0 (toAlg b)) = 0)
    (hc0 : augV4 (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (ha1 : augV4 (pi1 (toAlg a)) ≠ 0) (hb1 : augV4 (pi1 (toAlg b)) ≠ 0)
    (hxZ' : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0)
    (hxNot : x ∉ (groupCode a b c).C_X) (hwx : hammingNorm x = 4)
    (hz0_mem : zOfX x 0 ∈ (groupCode a b c).C_Z)
    (hz1_mem : zOfX x 1 ∈ (groupCode a b c).C_Z)
    (hz2_mem : zOfX x 2 ∈ (groupCode a b c).C_Z) :
    (groupCode a b c).zDistance ≤ 4 := by
  let u := blk x 0; let v := blk x 1; let w := blk x 2
  have hz0_eq : zOfX x 0 = ofBlks (rev 0) (rev w) (rev v) := by
    ext ⟨j, g⟩; fin_cases j <;> simp [zOfX, ofBlks, blk, v, w]
  have hz1_eq : zOfX x 1 = ofBlks (rev w) (rev 0) (rev u) := by
    ext ⟨j, g⟩; fin_cases j <;> simp [zOfX, ofBlks, blk, u, w]
  have hz2_eq : zOfX x 2 = ofBlks (rev v) (rev u) (rev 0) := by
    ext ⟨j, g⟩; fin_cases j <;> simp [zOfX, ofBlks, blk, u, v]
  rw [hz0_eq] at hz0_mem; rw [hz1_eq] at hz1_mem; rw [hz2_eq] at hz2_mem
  have hpi0_z0 := mem_im_hZ_pi0_of_mem_C_Z hz0_mem
  have hpi0_z1 := mem_im_hZ_pi0_of_mem_C_Z hz1_mem
  have hpi0_z2 := mem_im_hZ_pi0_of_mem_C_Z hz2_mem
  -- Every block u, v, w has EVEN weight!
  have hu_ev : Even (hammingNorm u) := by
    by_contra h; rw [Nat.not_even_iff_odd, odd_hammingNorm_iff_augV4_pi0] at h
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 hpi0_z2
    rw [h] at haug; exact one_ne_zero haug.2.1
  have hv_ev : Even (hammingNorm v) := by
    by_contra h; rw [Nat.not_even_iff_odd, odd_hammingNorm_iff_augV4_pi0] at h
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 hpi0_z2
    rw [h] at haug; exact one_ne_zero haug.1
  have hw_ev : Even (hammingNorm w) := by
    by_contra h; rw [Nat.not_even_iff_odd, odd_hammingNorm_iff_augV4_pi0] at h
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 hpi0_z0
    rw [h] at haug; exact one_ne_zero haug.2.1
  -- Algebraic H_Z x = 0 equations!
  rw [hZ_mulVec_eq_zero_iff] at hxZ'
  have hcu : toAlg c * toAlg u + toAlg a * toAlg w = 0 := by
    have := congrArg toAlg hxZ'.1
    simpa only [map_add, map_zero, toAlg_circMatrix_mulVec] using this
  have hcv : toAlg c * toAlg v + toAlg b * toAlg w = 0 := by
    have := congrArg toAlg hxZ'.2.1
    simpa only [map_add, map_zero, toAlg_circMatrix_mulVec] using this
  have hbu : toAlg b * toAlg u + toAlg a * toAlg v = 0 := by
    have := congrArg toAlg hxZ'.2.2
    simpa only [map_add, map_zero, toAlg_circMatrix_mulVec] using this
  -- Since pi1 a is a unit, pi1 x = (pi1 a * r, pi1 b * r, pi1 c * r)!
  let a1_inv : AddMonoidAlgebra F4 V4 := augV4 (pi1 (toAlg a)) • pi1 (toAlg a)
  have ha1_inv : pi1 (toAlg a) * a1_inv = 1 := mul_inv_v4_f4 ha1
  let r : AddMonoidAlgebra F4 V4 := a1_inv * pi1 (toAlg u)
  have hu1 : pi1 (toAlg u) = pi1 (toAlg a) * r := by
    dsimp only [r]; rw [← mul_assoc, ha1_inv, one_mul]
  have hv1 : pi1 (toAlg v) = pi1 (toAlg b) * r := by
    have h := congrArg pi1 hbu; simp only [map_add, map_mul, map_zero] at h
    have h' : pi1 (toAlg a) * pi1 (toAlg v) = pi1 (toAlg b) * pi1 (toAlg u) := by
      calc pi1 (toAlg a) * pi1 (toAlg v)
          = (pi1 (toAlg b) * pi1 (toAlg u) + pi1 (toAlg b) * pi1 (toAlg u)) +
              pi1 (toAlg a) * pi1 (toAlg v) := by
            have h2 : ∀ z : AddMonoidAlgebra F4 V4, z + z = 0 := fun z => by
              ext g; rw [coeff_add_apply, AddMonoidAlgebra.coeff_zero]
              exact add_self_k two_eq_zero_f4 _
            rw [h2, zero_add]
        _ = pi1 (toAlg b) * pi1 (toAlg u) +
            (pi1 (toAlg b) * pi1 (toAlg u) + pi1 (toAlg a) * pi1 (toAlg v)) := by abel
        _ = pi1 (toAlg b) * pi1 (toAlg u) := by rw [h, add_zero]
    dsimp only [r]
    calc pi1 (toAlg v) = (pi1 (toAlg a) * a1_inv) * pi1 (toAlg v) := by rw [ha1_inv, one_mul]
      _ = a1_inv * (pi1 (toAlg a) * pi1 (toAlg v)) := by ring
      _ = a1_inv * (pi1 (toAlg b) * pi1 (toAlg u)) := by rw [h']
      _ = pi1 (toAlg b) * (a1_inv * pi1 (toAlg u)) := by ring
  have hw1 : pi1 (toAlg w) = pi1 (toAlg c) * r := by
    have h := congrArg pi1 hcu; simp only [map_add, map_mul, map_zero] at h
    have h' : pi1 (toAlg a) * pi1 (toAlg w) = pi1 (toAlg c) * pi1 (toAlg u) := by
      calc pi1 (toAlg a) * pi1 (toAlg w)
          = (pi1 (toAlg c) * pi1 (toAlg u) + pi1 (toAlg c) * pi1 (toAlg u)) +
              pi1 (toAlg a) * pi1 (toAlg w) := by
            have h2 : ∀ z : AddMonoidAlgebra F4 V4, z + z = 0 := fun z => by
              ext g; rw [coeff_add_apply, AddMonoidAlgebra.coeff_zero]
              exact add_self_k two_eq_zero_f4 _
            rw [h2, zero_add]
        _ = pi1 (toAlg c) * pi1 (toAlg u) +
            (pi1 (toAlg c) * pi1 (toAlg u) + pi1 (toAlg a) * pi1 (toAlg w)) := by abel
        _ = pi1 (toAlg c) * pi1 (toAlg u) := by rw [h, add_zero]
    dsimp only [r]
    calc pi1 (toAlg w) = (pi1 (toAlg a) * a1_inv) * pi1 (toAlg w) := by rw [ha1_inv, one_mul]
      _ = a1_inv * (pi1 (toAlg a) * pi1 (toAlg w)) := by ring
      _ = a1_inv * (pi1 (toAlg c) * pi1 (toAlg u)) := by rw [h']
      _ = pi1 (toAlg c) * (a1_inv * pi1 (toAlg u)) := by ring
  -- r ≠ 0 (else 3 ∣ hammingNorm x = 4!).
  have hsum_wt : hammingNorm u + hammingNorm v + hammingNorm w = 4 := by
    have hs := hammingNorm_eq_sum_blk x; rw [hwx] at hs; exact hs.symm
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hu1 hv1 hw1
    have d1 := three_dvd_hammingNorm_of_pi1_eq_zero hu1
    have d2 := three_dvd_hammingNorm_of_pi1_eq_zero hv1
    have d3 := three_dvd_hammingNorm_of_pi1_eq_zero hw1
    have dsum : 3 ∣ 4 := by rw [← hsum_wt]; exact dvd_add (dvd_add d1 d2) d3
    exact (by decide : ¬ (3 ∣ 4)) dsum
  have hu_ne : u ≠ 0 := fun h => hr_ne (by
    have h' : pi1 (toAlg a) * r = 0 := by rw [← hu1, h, map_zero, map_zero]
    calc r = (pi1 (toAlg a) * a1_inv) * r := by rw [ha1_inv, one_mul]
      _ = a1_inv * (pi1 (toAlg a) * r) := by ring
      _ = 0 := by rw [h', mul_zero])
  have hv_ne : v ≠ 0 := fun h => hr_ne (by
    let b1_inv : AddMonoidAlgebra F4 V4 := augV4 (pi1 (toAlg b)) • pi1 (toAlg b)
    have hb1_inv : pi1 (toAlg b) * b1_inv = 1 := mul_inv_v4_f4 hb1
    have h' : pi1 (toAlg b) * r = 0 := by rw [← hv1, h, map_zero, map_zero]
    calc r = (pi1 (toAlg b) * b1_inv) * r := by rw [hb1_inv, one_mul]
      _ = b1_inv * (pi1 (toAlg b) * r) := by ring
      _ = 0 := by rw [h', mul_zero])
  have hwu_pos : 0 < hammingNorm u :=
    Nat.pos_of_ne_zero (fun h => hu_ne (hammingNorm_eq_zero.1 h))
  have hwv_pos : 0 < hammingNorm v :=
    Nat.pos_of_ne_zero (fun h => hv_ne (hammingNorm_eq_zero.1 h))
  obtain ⟨mu, hmu⟩ := hu_ev; obtain ⟨mv, hmv⟩ := hv_ev; obtain ⟨mw, hmw⟩ := hw_ev
  have hwu2 : hammingNorm u = 2 := by omega
  have hwv2 : hammingNorm v = 2 := by omega
  have hww0 : w = 0 := hammingNorm_eq_zero.1 (by omega)
  have hcu0 : pi0 (toAlg c) * pi0 (toAlg u) = 0 := by
    have h := congrArg pi0 hcu
    simpa only [hww0, map_zero, map_add, map_mul, mul_zero, add_zero] using h
  have hcv0 : pi0 (toAlg c) * pi0 (toAlg v) = 0 := by
    have h := congrArg pi0 hcv
    simpa only [hww0, map_zero, map_add, map_mul, mul_zero, add_zero] using h
  have hbu0 : pi0 (toAlg b) * pi0 (toAlg u) + pi0 (toAlg a) * pi0 (toAlg v) = 0 := by
    have h := congrArg pi0 hbu
    simpa only [map_zero, map_add, map_mul] using h
  have hpi0_z0' : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q := by
    simpa only [hww0, map_zero] using hpi0_z0
  have hpi0_z2' : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q := by
    simpa only [map_zero] using hpi0_z2
  by_cases hr0 : augV4 r = 0
  · exfalso
    exact contradiction_of_aug_r_zero_v4z3 ha0 hb0 hc0 hdet0 hb1 ha1_inv hu1 hv1
      hwu2 hwv2 hcu0 hbu0 hpi0_z0' hpi0_z2' hr0
  · exact zDistance_le_four_of_aug_r_ne_zero_v4z3 ha0 hb0 hc0 hdet0 hxNot hu1 hv1 hw1
      hwu2 hwv2 hww0 hcu0 hcv0 hbu0 hpi0_z0' hpi0_z1 hpi0_z2' hr0

/-- **Theorem B2 (`e₀`-non-principal and `a₁, b₁` units ⇒ `d_Z ≤ d_X`)**: on `V₄ × ℤ₃`, whenever
the `𝔽₂[V₄]` projection is non-principal and `pi1 a, pi1 b` are units in `𝔽₄[V₄]`,
`(groupCode a b c).zDistance ≤ (groupCode a b c).xDistance`. -/
private theorem zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab
    {a b c : V4Z3 → F2}
    (hnotP0 : ¬ IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg b)) (pi0 (toAlg c)))
    (ha1 : augV4 (pi1 (toAlg a)) ≠ 0) (hb1 : augV4 (pi1 (toAlg b)) ≠ 0) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have hunit2 : ∀ r : AddMonoidAlgebra F2 V4, augV4 r ≠ 0 → ∃ ri, r * ri = 1 :=
    fun r hr => ⟨r, mul_inv_v4_f2 hr⟩
  have hinv2 : ∀ c : F2, c ≠ 0 → ∃ d : F2, c * d = 1 := fun c hc =>
    ⟨1, by rw [(f2_cases_t12 c).resolve_left hc, mul_one]⟩
  have hmul2 : ∀ x y : F2, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => by
    rcases f2_cases_t12 x with rfl | rfl
    · exact Or.inl rfl
    · rw [one_mul] at h; exact Or.inr h
  obtain ⟨ha0, hb0, hc0, hdet0⟩ :=
    augV4_zero_and_exists_det_ne_zero_of_not_isPrincipalTriple_v4
      two_eq_zero_f2_t12 hmul2 hinv2 hunit2 hnotP0
  cases hd : (groupCode a b c).xDistance with
  | top => exact le_top
  | coe d =>
    by_cases h3 : d ≤ 3
    · rw [← hd]
      exact zDistance_le_xDistance_of_xDistance_le_three (by rw [hd]; exact_mod_cast h3)
    by_cases hodd : Odd d
    · rw [← hd]
      exact zDistance_le_xDistance_of_aug_eq_zero_of_xDistance_odd
        (by rw [augAlg_eq_augV4_pi0, ha0]) (by rw [augAlg_eq_augV4_pi0, hb0])
        (by rw [augAlg_eq_augV4_pi0, hc0]) hd hodd
    by_cases h6 : 6 ≤ d
    · have hdz6 : (groupCode a b c).zDistance ≤ (Fintype.card V4Z3 / 2 : ℕ) := by
        have hnotP_proj : ¬ IsPrincipalTriple (toAlg (projOdd a)) (toAlg (projOdd b))
            (toAlg (projOdd c)) := by
          simpa only [pi0_toAlg_eq_toAlg_projOdd] using hnotP0
        exact zDistance_le_half_card_of_elemProdCyclic_prod_odd_of_proj_not_isPrincipalTriple
          (E := ZMod 2) (C := ZMod 2) (G₂ := ZMod 3)
          (fun x => by revert x; decide) (e := 1) (fun y => by revert y; decide)
          (by decide) hnotP_proj
      have hcard6 : Fintype.card V4Z3 / 2 = 6 := by decide
      rw [hcard6] at hdz6
      exact hdz6.trans (by exact_mod_cast h6)
    -- Remaining case: d = 4!
    have hd4 : d = 4 := by
      have hev : Even d := Nat.not_odd_iff_even.1 hodd
      obtain ⟨m, hm⟩ := hev
      omega
    subst hd4
    -- Extract a weight-4 X-logical x ∈ C_Z^⊥ \ C_X.
    have hex : ∃ x : Fin 3 × V4Z3 → F2,
        x ∈ (groupCode a b c).C_Z.dual ∧ x ∉ (groupCode a b c).C_X ∧ hammingNorm x = 4 := by
      by_contra hnone; push Not at hnone
      have hge : ((5 : ℕ) : ℕ∞) ≤ (groupCode a b c).xDistance := by
        rw [CSSCode.xDistance, le_iInf_iff]
        rintro ⟨x, hx, hnot⟩
        have hle := CSSCode.xDistance_le hx hnot
        rw [hd] at hle
        have h4 : 4 ≤ hammingNorm x := by exact_mod_cast hle
        have hne : hammingNorm x ≠ 4 := hnone x hx hnot
        exact_mod_cast (by omega : 5 ≤ hammingNorm x)
      rw [hd] at hge
      have : 5 ≤ 4 := by exact_mod_cast hge
      omega
    obtain ⟨x, hxZ, hxNot, hwx⟩ := hex
    have hxZ' : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
      simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] using hxZ
    have hmemX : ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_X.dual := fun j => by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      exact hX_mulVec_zOfX a b c hxZ' j
    by_cases hallZ : zOfX x 0 ∈ (groupCode a b c).C_Z ∧ zOfX x 1 ∈ (groupCode a b c).C_Z ∧
        zOfX x 2 ∈ (groupCode a b c).C_Z
    · rcases hallZ with ⟨hz0_mem, hz1_mem, hz2_mem⟩
      exact zDistance_le_four_of_weight_four_xLogical_units_pi1_ab ha0 hb0 hc0 hdet0 ha1 hb1
        hxZ' hxNot hwx hz0_mem hz1_mem hz2_mem
    · push Not at hallZ
      have hbound : ∀ j : Fin 3, zOfX x j ∉ (groupCode a b c).C_Z →
          (groupCode a b c).zDistance ≤ 4 := fun j hjnot => by
        have hle := CSSCode.zDistance_le (hmemX j) hjnot
        have hw := hammingNorm_zOfX_add x j
        have hwle : hammingNorm (zOfX x j) ≤ 4 := by omega
        exact hle.trans (by exact_mod_cast hwle)
      by_cases h0 : zOfX x 0 ∈ (groupCode a b c).C_Z
      · by_cases h1 : zOfX x 1 ∈ (groupCode a b c).C_Z
        · exact hbound 2 (hallZ h0 h1)
        · exact hbound 1 h1
      · exact hbound 0 h0

/-- **Unconditional Menon et al. (arXiv:2508.10714v2) Theorem `thm::dzdx` (`d_Z ≤ d_X`) on
`V₄ × ℤ₃ = (ℤ₂ × ℤ₂) × ℤ₃` (`|G| = 12`, `36` qubits)**. -/
theorem zDistance_le_xDistance_v4z3 (a b c : (ZMod 2 × ZMod 2) × ZMod 3 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h3 : (groupCode a b c).xDistance ≤ 3
  · exact zDistance_le_xDistance_of_xDistance_le_three h3
  have h4le : (4 : ℕ∞) ≤ (groupCode a b c).xDistance := by
    cases hd : (groupCode a b c).xDistance with
    | top => exact le_top
    | coe d =>
      rw [hd] at h3
      have : ¬ d ≤ 3 := fun h => h3 (by exact_mod_cast h)
      exact_mod_cast (by omega : 4 ≤ d)
  by_cases hP1 : IsPrincipalTriple (pi1 (toAlg a)) (pi1 (toAlg b)) (pi1 (toAlg c))
  · by_cases hP0 : IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg b)) (pi0 (toAlg c))
    · exact zDistance_le_xDistance_of_isPrincipalTriple (isPrincipalTriple_of_pi0_of_pi1 hP0 hP1)
    · -- e0 non-principal: split by how many of {pi1 a, pi1 b, pi1 c} lie in m1!
      by_cases ha1 : augV4 (pi1 (toAlg a)) = 0
      · by_cases hb1 : augV4 (pi1 (toAlg b)) = 0
        · rw [← zDistance_swap12, ← zDistance_swap01, ← xDistance_swap12, ← xDistance_swap01]
          have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg c)) (pi0 (toAlg a)) (pi0 (toAlg b)) := by
            rintro ⟨g, c', a', b', w, u, v, hc', ha', hb', hbez⟩
            exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
          have h4le' : (4 : ℕ∞) ≤ (groupCode c a b).xDistance := by
            rw [xDistance_swap01, xDistance_swap12]; exact h4le
          exact (zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc hP0' ha1 hb1).trans
            h4le'
        · by_cases hc1 : augV4 (pi1 (toAlg c)) = 0
          · rw [← zDistance_swap01, ← xDistance_swap01]
            have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg b)) (pi0 (toAlg a)) (pi0 (toAlg c)) := by
              rintro ⟨g, b', a', c', v, u, w, hb', ha', hc', hbez⟩
              exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
            have h4le' : (4 : ℕ∞) ≤ (groupCode b a c).xDistance := by
              rw [xDistance_swap01]; exact h4le
            exact (zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc hP0' ha1 hc1).trans
              h4le'
          · -- pi1 b, pi1 c are units!
            rw [← zDistance_swap01, ← zDistance_swap12, ← xDistance_swap01, ← xDistance_swap12]
            have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg b)) (pi0 (toAlg c)) (pi0 (toAlg a)) := by
              rintro ⟨g, b', c', a', v, w, u, hb', hc', ha', hbez⟩
              exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
            exact zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab hP0' hb1 hc1
      · by_cases hb1 : augV4 (pi1 (toAlg b)) = 0
        · by_cases hc1 : augV4 (pi1 (toAlg c)) = 0
          · exact (zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc hP0 hb1 hc1).trans
              h4le
          · -- pi1 a, pi1 c are units!
            rw [← zDistance_swap12, ← xDistance_swap12]
            have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg c)) (pi0 (toAlg b)) := by
              rintro ⟨g, a', c', b', u, w, v, ha', hc', hb', hbez⟩
              exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
            exact zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab hP0' ha1 hc1
        · exact zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab hP0 ha1 hb1
  · exact (zDistance_le_four_of_not_isPrincipalTriple_pi1 hP1).trans h4le

/-- On `V₄ × ℤ₃ = (ℤ₂ × ℤ₂) × ℤ₃`, the overall distance of every tricycle code equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_v4z3 (a b c : (ZMod 2 × ZMod 2) × ZMod 3 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_v4z3 a b c)]

/-- Unconditional `d_Z ≤ d_X` on `ℤ₂ × ℤ₂ × ℤ₃` (right-associated product). -/
theorem zDistance_le_xDistance_z2_z2_z3 (a b c : ZMod 2 × ZMod 2 × ZMod 3 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  let e : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ ZMod 2 × ZMod 2 × ZMod 3 :=
    { toFun := fun ⟨⟨x, y⟩, z⟩ => (x, y, z)
      invFun := fun ⟨x, y, z⟩ => ((x, y), z)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_add' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ => rfl }
  exact zDistance_le_xDistance_of_addEquiv e a b c
    (zDistance_le_xDistance_v4z3 (a ∘ e) (b ∘ e) (c ∘ e))

/-- On `ℤ₂ × ℤ₂ × ℤ₃`, the overall distance of every tricycle code equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_z2_z2_z3 (a b c : ZMod 2 × ZMod 2 × ZMod 3 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_z2_z2_z3 a b c)]

end TheoremB2

/-! ### Part 7: Unconditional `d_Z ≤ d_X` for Every Finite Abelian Group of Order `≤ 15` -/

section SmallOrderFifteen

private noncomputable def addEquivV4Z3OfOrderTwelve {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : Fintype.card G = 12) {e1 e2 y : G}
    (he1 : e1 + e1 = 0) (he2 : e2 + e2 = 0) (he10 : e1 ≠ 0) (he20 : e2 ≠ 0) (he12 : e1 ≠ e2)
    (hy3 : (3 : ℕ) • y = 0) (hy0 : y ≠ 0) :
    V4Z3 ≃+ G := by
  have h2ns : ∀ (a : ZMod 2) (e : G), e + e = 0 →
      (a + a).val • e = 0 := fun a e _ => by
    have haa : a + a = 0 := by revert a; decide
    rw [haa]; simp
  have hadd2 : ∀ (a b : ZMod 2) (e : G), e + e = 0 →
      (a + b).val • e = a.val • e + b.val • e := fun a b e he => by
    have hc : a = 0 ∨ a = 1 := by revert a; decide
    have hd : b = 0 ∨ b = 1 := by revert b; decide
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · simp
    · simp
    · simp
    · change ((1 : ZMod 2) + 1).val • e = (1 : ℕ) • e + (1 : ℕ) • e
      rw [show (1 : ZMod 2) + 1 = 0 by decide, one_nsmul, he]; simp
  have hadd3 : ∀ (a b : ZMod 3), (a + b).val • y = a.val • y + b.val • y := fun a b => by
    rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · change ((1 : ZMod 3) + 1).val • y = (1 : ℕ) • y + (1 : ℕ) • y
      rw [show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3).val = 2 by decide, two_nsmul,
        one_nsmul]
    · change ((1 : ZMod 3) + 2).val • y = (1 : ℕ) • y + (2 : ℕ) • y
      rw [show (1 : ZMod 3) + 2 = 0 by decide, ← add_nsmul, hy3]; simp
    · simp
    · change ((2 : ZMod 3) + 1).val • y = (2 : ℕ) • y + (1 : ℕ) • y
      rw [show (2 : ZMod 3) + 1 = 0 by decide, ← add_nsmul, hy3]; simp
    · change ((2 : ZMod 3) + 2).val • y = (2 : ℕ) • y + (2 : ℕ) • y
      rw [show (2 : ZMod 3) + 2 = 1 by decide, show (1 : ZMod 3).val = 1 by decide, ← add_nsmul]
      calc (1 : ℕ) • y = (1 : ℕ) • y + (3 : ℕ) • y := by rw [hy3, add_zero]
        _ = (2 + 2 : ℕ) • y := by rw [← add_nsmul]
  let f : V4Z3 →+ G :=
    { toFun := fun ⟨⟨a, b⟩, c⟩ => a.val • e1 + b.val • e2 + c.val • y
      map_zero' := by simp
      map_add' := fun ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ => by
        change (a1 + a2).val • e1 + (b1 + b2).val • e2 + (c1 + c2).val • y =
          (a1.val • e1 + b1.val • e2 + c1.val • y) + (a2.val • e1 + b2.val • e2 + c2.val • y)
        rw [hadd2 a1 a2 e1 he1, hadd2 b1 b2 e2 he2, hadd3 c1 c2]; abel }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c⟩ h
    change a.val • e1 + b.val • e2 + c.val • y = 0 at h
    -- Double h to kill e1 and e2!
    have h2y : (c.val + c.val) • y = 0 := by
      have hdouble : (a.val • e1 + b.val • e2 + c.val • y) +
          (a.val • e1 + b.val • e2 + c.val • y) = 0 := by rw [h, add_zero]
      have ha2 : a.val • e1 + a.val • e1 = 0 := by
        rw [← smul_add, he1, smul_zero]
      have hb2 : b.val • e2 + b.val • e2 = 0 := by
        rw [← smul_add, he2, smul_zero]
      calc (c.val + c.val) • y = c.val • y + c.val • y := add_nsmul _ _ _
        _ = (a.val • e1 + a.val • e1) + (b.val • e2 + b.val • e2) + (c.val • y + c.val • y) := by
            rw [ha2, hb2, zero_add, zero_add]
        _ = (a.val • e1 + b.val • e2 + c.val • y) + (a.val • e1 + b.val • e2 + c.val • y) := by
            abel
        _ = 0 := hdouble
    have hc0 : c = 0 := by
      rcases zmod3_cases c with rfl | rfl | rfl
      · rfl
      · exfalso
        have h2y' : (2 : ℕ) • y = 0 := by
          simpa only [show (1 : ZMod 3).val = 1 by decide] using h2y
        apply hy0
        calc y = (1 : ℕ) • y + (2 : ℕ) • y := by rw [h2y', add_zero, one_nsmul]
          _ = (3 : ℕ) • y := by rw [← add_nsmul]
          _ = 0 := hy3
      · exfalso
        have h4y : (4 : ℕ) • y = 0 := by
          simpa only [show (2 : ZMod 3).val = 2 by decide] using h2y
        apply hy0
        calc y = (1 : ℕ) • y + (3 : ℕ) • y := by rw [hy3, add_zero, one_nsmul]
          _ = (4 : ℕ) • y := by rw [← add_nsmul]
          _ = 0 := h4y
    subst hc0
    simp only [ZMod.val_zero, zero_smul, add_zero] at h
    have ha_c : a = 0 ∨ a = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a
    have hb_c : b = 0 ∨ b = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b
    rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl
    · rfl
    · exfalso; simp only [ZMod.val_zero, zero_smul, zero_add,
        show (1 : ZMod 2).val = 1 by decide, one_nsmul] at h; exact he20 h
    · exfalso; simp only [ZMod.val_zero, zero_smul, add_zero,
        show (1 : ZMod 2).val = 1 by decide, one_nsmul] at h; exact he10 h
    · exfalso; simp only [show (1 : ZMod 2).val = 1 by decide, one_nsmul] at h
      apply he12
      calc e1 = e1 + (e2 + e2) := by rw [he2, add_zero]
        _ = (e1 + e2) + e2 := by abel
        _ = e2 := by rw [h, zero_add]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by rw [hcard]; decide⟩
  exact AddEquiv.ofBijective f hbij

/-- **Unconditional Menon et al. (arXiv:2508.10714v2) Theorem `thm::dzdx` (`d_Z ≤ d_X`) for
EVERY finite abelian group `G` of order at most `15`**:
combines `|G| ≤ 11` (`TricycleOrderEight`), `|G| = 12` (either `|G[2]| ≤ 2` or `G ≃+ V₄ × ℤ₃`),
and `|G| ∈ {13, 14, 15}` (all have `4 ∤ |G|`, hence `|G[2]| ≤ 2`). -/
theorem zDistance_le_xDistance_of_card_le_fifteen {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G ≤ 15) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h11 : Fintype.card G ≤ 11
  · exact zDistance_le_xDistance_of_card_le_eleven h11 a b c
  by_cases h2 : Fintype.card {g : G // g + g = 0} ≤ 2
  · exact zDistance_le_xDistance_of_twoTorsion_le_two h2 a b c
  · -- |G[2]| > 2 is a power of 2 dividing |G| ∈ {12, 13, 14, 15}, forcing |G| = 12 and |G[2]| = 4!
    let T : AddSubgroup G :=
      { carrier := {g : G | g + g = 0}
        zero_mem' := add_zero 0
        add_mem' := fun {x y} hx hy => by
          change (x + y) + (x + y) = 0
          calc (x + y) + (x + y) = (x + x) + (y + y) := by abel
            _ = 0 := by rw [hx, hy, add_zero]
        neg_mem' := fun {x} hx => by
          change (-x) + (-x) = 0
          calc (-x) + (-x) = -(x + x) := by abel
            _ = 0 := by rw [hx, neg_zero] }
    let sm : F2 → T → T := fun r x => if r = 0 then 0 else x
    let : Module F2 T :=
      { smul := sm
        one_smul := fun x => by change sm 1 x = x; simp [sm]
        mul_smul := fun r s x => by
          change sm (r * s) x = sm r (sm s x)
          rcases f2_cases_t12 r with rfl | rfl <;> rcases f2_cases_t12 s with rfl | rfl <;>
            simp [sm]
        smul_zero := fun r => by
          change sm r 0 = 0
          rcases f2_cases_t12 r with rfl | rfl <;> simp [sm]
        smul_add := fun r x y => by
          change sm r (x + y) = sm r x + sm r y
          rcases f2_cases_t12 r with rfl | rfl <;> simp [sm]
        add_smul := fun r s x => by
          change sm (r + s) x = sm r x + sm s x
          rcases f2_cases_t12 r with rfl | rfl <;> rcases f2_cases_t12 s with rfl | rfl
          · simp [sm]
          · simp [sm]
          · simp [sm]
          · simp only [F2.add_self, sm, ↓reduceIte, one_ne_zero]
            exact Subtype.ext x.property.symm
        zero_smul := fun x => by change sm 0 x = 0; simp [sm] }
    have hcardT_pow : Fintype.card T = 2 ^ Module.finrank F2 T := by
      have eB := (Module.finBasis F2 T).equivFun
      rw [Fintype.card_congr eB.toEquiv, Fintype.card_fun, Fintype.card_fin,
        show Fintype.card F2 = 2 by decide]
    have hdvd : Fintype.card T ∣ Fintype.card G :=
      ⟨T.index, by
        rw [mul_comm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact T.index_mul_card.symm⟩
    have hcardT_eq : Fintype.card T = Fintype.card {g : G // g + g = 0} := rfl
    have hdim_ge2 : 2 ≤ Module.finrank F2 T := by
      by_contra hlt
      have hle2 : 2 ^ Module.finrank F2 T ≤ 2 := by
        calc 2 ^ Module.finrank F2 T ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 2 := by norm_num
      omega
    have h4dvdT : 4 ∣ Fintype.card T := by
      rw [hcardT_pow]
      exact ⟨2 ^ (Module.finrank F2 T - 2), by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hdim_ge2]⟩
    have h4dvdG : 4 ∣ Fintype.card G := dvd_trans h4dvdT hdvd
    have hcardG12 : Fintype.card G = 12 := by
      obtain ⟨k, hk⟩ := h4dvdG
      omega
    have hcardT4 : Fintype.card T = 4 := by
      have hle : Fintype.card T ≤ 12 := by rw [← hcardG12]; exact Nat.le_of_dvd (by omega) hdvd
      have hlt4 : Module.finrank F2 T < 3 := by
        by_contra hge3
        have h8dvdT : 8 ∣ Fintype.card T := by
          rw [hcardT_pow]
          exact ⟨2 ^ (Module.finrank F2 T - 3), by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
        have h8dvdG : 8 ∣ 12 := hcardG12 ▸ dvd_trans h8dvdT hdvd
        exact (by decide : ¬ (8 ∣ 12)) h8dvdG
      have hdim2 : Module.finrank F2 T = 2 := by omega
      rw [hcardT_pow, hdim2]; norm_num
    -- Pick two distinct nonzero elements e1, e2 ∈ T!
    have hex_e1 : ∃ e1 : T, e1 ≠ 0 := by
      have hnt : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne (0 : T)
    obtain ⟨e1, he1_ne⟩ := hex_e1
    have hex_e2 : ∃ e2 : T, e2 ≠ 0 ∧ e2 ≠ e1 := by
      let S2 : Finset T := {0, e1}
      have hcardS2 : S2.card ≤ 2 := Finset.card_le_two
      have hne : (Finset.univ \ S2).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : (Finset.univ : Finset T) ⊆ S2 := Finset.sdiff_eq_empty_iff_subset.1 hemp
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, hcardT4] at this
        omega
      obtain ⟨e2, he2⟩ := hne
      have he2' := (Finset.mem_sdiff.1 he2).2
      simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at he2'
      exact ⟨e2, he2'.1, he2'.2⟩
    obtain ⟨e2, he2_ne, he12_ne⟩ := hex_e2
    -- By Cauchy's theorem (3 ∣ |G| = 12), pick y : G of additive order 3!
    have h3dvd : 3 ∣ Fintype.card G := by rw [hcardG12]; decide
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨y, hy_ord⟩ := exists_prime_addOrderOf_dvd_card 3 h3dvd
    have hy3 : (3 : ℕ) • y = 0 := by rw [← hy_ord]; exact addOrderOf_nsmul_eq_zero y
    have hy0 : y ≠ 0 := fun h => by
      rw [h, addOrderOf_zero] at hy_ord; exact (by decide : (1 : ℕ) ≠ 3) hy_ord
    let e : V4Z3 ≃+ G := addEquivV4Z3OfOrderTwelve hcardG12 e1.property e2.property
      (fun h => he1_ne (Subtype.ext h)) (fun h => he2_ne (Subtype.ext h))
      (fun h => he12_ne (Subtype.ext h.symm)) hy3 hy0
    exact zDistance_le_xDistance_of_addEquiv e a b c
      (zDistance_le_xDistance_v4z3 (a ∘ e) (b ∘ e) (c ∘ e))

/-- For every finite abelian group `G` of order at most `15`, the overall code distance of every
tricycle code on `G` equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_card_le_fifteen {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hcard : Fintype.card G ≤ 15) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode,
    min_eq_right (zDistance_le_xDistance_of_card_le_fifteen hcard a b c)]

/-- Any hypothetical abelian tricycle counterexample to `d_Z ≤ d_X` must have group order at
least `16` (`16 ≤ |G|`), pushing the smallest possible open order from `12` to `16`. -/
theorem sixteen_le_card_of_xDistance_lt_zDistance {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c : G → F2}
    (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    16 ≤ Fintype.card G := by
  by_contra hlt16
  exact not_lt_of_ge (zDistance_le_xDistance_of_card_le_fifteen (by omega) a b c) hlt

end SmallOrderFifteen

end Tricycle
