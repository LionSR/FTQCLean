/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Procedures
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PrimeLetters

/-!
# A universal set of letters which contains the gates of the CSS alphabet

This is the case of qubits, in which the gates of the polynomial library alone are not universal.
The letters are the letters of `PolynomialBase.letters 2` on five qubits, that is the elementary
gates on every ordered choice of sites, their inverses and the padded gates on one and two sites,
together with the phase rotation `|a⟩ ↦ i^a |a⟩` on every one of the five qubits and its inverse.

The set is universal because the group it generates contains the universal set of Theorem 11: on any
three of the five qubits the classical generators are products of exchanges, shifts and the Toffoli
gate, the three simultaneous Hadamard gates are a product of three Fourier gates, and the last
generator is the phase rotation itself.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.CSSBase

noncomputable section

open Target TwoBlockSumBoundary.PolynomialFrame PrimeGates ReversibleArithmetic CSSMachine
open PolynomialDensity (permutation permutation_mul permutation_inv located factor factor_entry
  relabel relabel_apply Universal ScalarSet cut)

local notation "κ" => ZMod 2
local notation "Q₂" => fieldPorts 2
local notation "T" => (ZMod 2 × ZMod 2) × ZMod 2
local notation "XY" => extend (PrimeGates.exchange 2)
local notation "XZ" => PrimeGates.swapXZ 2
local notation "U₃" => Matrix.unitaryGroup ((ZMod 2 × ZMod 2) × ZMod 2) ℂ

/-! ### The phase rotation on one of five qubits -/

/-- The phase rotation `|a⟩ ↦ i^a |a⟩` as a unitary. -/
def quarter : Matrix.unitaryGroup (Wire one Q₂) ℂ :=
  ⟨quarterGate, Matrix.mem_unitaryGroup_iff'.mpr quarter_gram⟩

/-- A choice of one of the five sites, and an order of the others. -/
abbrev Spot := five ≃ one ⊕ PolynomialBase.Core.spare false

/-- The phase rotation at one site, with the identity on the other four. -/
def turned (e : Spot) : Matrix.unitaryGroup (Wire five Q₂) ℂ := located (cut Q₂ e) quarter

theorem quarter_fourth : quarter * (quarter * (quarter * quarter)) = 1 := by
  apply Subtype.ext
  change quarterGate * (quarterGate * (quarterGate * quarterGate)) = 1
  simp only [quarterGate, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext x
  unfold quarterPhase
  split_ifs
  · simp
  linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq

/-- Three phase rotations undo one. -/
theorem turned_inverse (e : Spot) : (turned e)⁻¹ = turned e * (turned e * turned e) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [turned, ← map_mul, ← map_mul, ← map_mul, quarter_fourth, map_one]

/-! ### The letters -/

/-- The phase rotations at the five sites and their inverses. -/
def turns : Set (Matrix.unitaryGroup (Wire five Q₂) ℂ) :=
  Set.range turned ∪ Set.range fun e => (turned e)⁻¹

/-- The letters: the elementary gates of the polynomial library on five qubits with their inverses,
the padded gates on one and two qubits, and the phase rotations with their inverses. -/
def letters : Set (Matrix.unitaryGroup (Wire five Q₂) ℂ) := PolynomialBase.letters 2 ∪ turns

/-- The target hardware: letters of arity five, blanks in the state `0`. -/
def cssSetUp : SetUp Q₂ where
  blank := (0 : κ)
  arity := five
  letters := letters

theorem letters_finite : cssSetUp.letters.Finite :=
  PolynomialBase.letters_finite.union ((Set.finite_range _).union (Set.finite_range _))

theorem letters_inverse : ∀ g ∈ letters, g⁻¹ ∈ letters := by
  rintro _ ((hg | ⟨c, rfl⟩) | ⟨e, rfl⟩ | ⟨e, rfl⟩)
  · refine .inl (.inl ?_)
    rcases hg with hg | ⟨g, hg, rfl⟩
    · exact .inr ⟨_, hg, rfl⟩
    exact (congrArg (· ∈ symmetric 2) (inv_inv g)).mpr (.inl hg)
  · obtain ⟨d, hd⟩ := c.pad_inverse
    exact .inl (.inr ⟨d, hd⟩)
  · exact .inr (.inr ⟨e, rfl⟩)
  exact .inr (.inl ⟨e, (inv_inv _).symm⟩)

/-! ### Bits as residues modulo two -/

/-- The bit of a residue modulo two. -/
def truth : κ ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

/-- Three residues as three bits. -/
def truths : T ≃ CSSGates.Cube := (truth.prodCongr truth).prodCongr truth

theorem hadamard_entry (x y : κ) :
    CSSGates.hadamard (truth x) (truth y) = weightedFourier 2 1 x y := by
  have h : QuditPauli.phaseChar 2 1 = -1 := by
    rw [QuditPauli.phaseChar_apply, show (1 : κ).val = 1 from rfl, Nat.cast_one, Nat.cast_two,
      show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have h₀ : ∀ a : κ, a = 0 ∨ a = 1 := by decide
  rw [weightedFourier_apply, Units.val_one, one_mul]
  rcases h₀ x with rfl | rfl <;> rcases h₀ y with rfl | rfl <;>
    simp [CSSGates.hadamard, truth, h, Complex.invSqrtTwo, Complex.invSqrt]

/-! ### The generators on three qubits -/

section Three

variable {K : Subgroup (Matrix.unitaryGroup ((ZMod 2 × ZMod 2) × ZMod 2) ℂ)}

/-- Renaming the basis by a permutation is a conjugation. -/
theorem relabel_perm (e : Equiv.Perm T) (u : U₃) :
    relabel e u = permutation e⁻¹ * (u * permutation e) := by
  apply Subtype.ext
  rw [relabel_apply]
  ext x y
  change _ = (forwardMatrix e⁻¹ * (u.val * forwardMatrix e)) x y
  simp only [Matrix.mul_apply, forward_entry, Equiv.symm_apply_eq, Equiv.Perm.inv_def,
    Equiv.symm_symm, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, ite_true, Matrix.submatrix_apply]

theorem relabel_mem {e : Equiv.Perm T} {u : U₃} (he : permutation e ∈ K) (hu : u ∈ K) :
    relabel e u ∈ K := by
  rw [relabel_perm, permutation_inv]
  exact K.mul_mem (K.inv_mem he) (K.mul_mem hu he)

theorem relabel_classical {e : Equiv.Perm CSSGates.Cube} {f : Equiv.Perm T}
    (h : ∀ x, truths.symm (e (truths x)) = f x) :
    relabel truths (permutation e) = permutation f := by
  apply Subtype.ext
  rw [relabel_apply, CSSGates.transport_perm]
  exact congrArg (fun g => (permutation g).val) (Equiv.ext h)

/-- The Hadamard gate on all three qubits is a product of three gates on one qubit. -/
theorem relabel_walsh : relabel truths CSSGates.walsh =
    relabel (XY) (primitive (.fourier 1)) * (primitive (.fourier 1) *
      relabel (XZ) (relabel (XY) (primitive (.fourier 1)))) := by
  let H := weightedFourier 2 1
  have h (x y : T) : (primitive (.fourier 1)).val x y =
      (((1 : Matrix κ κ ℂ) ⊗ₖ H) ⊗ₖ (1 : Matrix κ κ ℂ)) x y := rfl
  have h₁ : (relabel (XY) (primitive (.fourier 1))).val =
      (H ⊗ₖ (1 : Matrix κ κ ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    rw [relabel_apply]
    ext x y
    rw [Matrix.submatrix_apply, h]
    change (1 : Matrix κ κ ℂ) x.1.2 y.1.2 * H x.1.1 y.1.1 * (1 : Matrix κ κ ℂ) x.2 y.2 =
      H x.1.1 y.1.1 * (1 : Matrix κ κ ℂ) x.1.2 y.1.2 * (1 : Matrix κ κ ℂ) x.2 y.2
    ring
  have h₃ : (relabel (XZ) (relabel (XY) (primitive (.fourier 1)))).val =
      ((1 : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) ⊗ₖ H := by
    rw [relabel_apply, h₁]
    ext x y
    change H x.2 y.2 * (1 : Matrix κ κ ℂ) x.1.2 y.1.2 * (1 : Matrix κ κ ℂ) x.1.1 y.1.1 =
      (1 : Matrix κ κ ℂ) x.1.1 y.1.1 * (1 : Matrix κ κ ℂ) x.1.2 y.1.2 * H x.2 y.2
    ring
  apply Subtype.ext
  change _ = (relabel (XY) (primitive (.fourier 1))).val *
    ((primitive (.fourier 1)).val *
      (relabel (XZ) (relabel (XY) (primitive (.fourier 1)))).val)
  rw [h₁, h₃, show (primitive (.fourier 1)).val = _ from Matrix.ext h]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [relabel_apply]
  ext x y
  change CSSGates.hadamard (truth x.1.1) (truth y.1.1) *
    CSSGates.hadamard (truth x.1.2) (truth y.1.2) * CSSGates.hadamard (truth x.2) (truth y.2) = _
  simp only [hadamard_entry]
  rfl

/-- A group which contains the elementary gates of the polynomial library on three qubits and the
phase rotation contains the generators of the CSS gates. -/
theorem seeds (h : ∀ g : PrimeGates.Basic 2, primitive g ∈ K)
    (hq : relabel truths CSSGates.phase3 ∈ K) :
    ∀ x, relabel truths (CSSGates.matrix x) ∈ K := by
  have hxy : permutation (XY) ∈ K := h .swapXY
  have hxz : permutation (XZ) ∈ K := h .swapXZ
  have hf : primitive (.fourier 1) ∈ K := h (.fourier 1)
  have hc {e f : Equiv.Perm T} (he : permutation e ∈ K) (hf : permutation f ∈ K) :
      permutation (e * f) ∈ K := permutation_mul e f ▸ K.mul_mem he hf
  rintro (_ | _ | _ | _ | _)
  · rw [CSSGates.matrix, relabel_classical (f := XY * XZ) (by decide)]
    exact hc hxy hxz
  · rw [CSSGates.matrix, relabel_classical (f := XZ * slide (fun _ => 1) * XZ)
      (by decide)]
    exact hc (hc hxz (h (.shift 1))) hxz
  · rw [CSSGates.matrix, relabel_classical (f := XZ * PrimeGates.multiply 2 * XZ) (by decide)]
    exact hc (hc hxz (h .toffoli)) hxz
  · rw [CSSGates.matrix, relabel_walsh]
    exact K.mul_mem (relabel_mem hxy hf) (K.mul_mem hf (relabel_mem hxz (relabel_mem hxy hf)))
  exact hq

end Three

/-! ### Density on five qubits -/

/-- Three residues as a word on three sites. -/
def tripled : (Fin 2 ⊕ Unit → κ) ≃ T :=
  (Equiv.sumArrowEquivProdArrow (Fin 2) Unit κ).trans
    ((finTwoArrowEquiv κ).prodCongr (Equiv.funUnique Unit κ))

/-- The universal set of Theorem 11, on three residues modulo two. -/
def seeded : Set (Matrix.unitaryGroup (Fin 2 ⊕ Unit → κ) ℂ) :=
  relabel tripled '' (relabel truths '' CSSGates.letters)

theorem located_tripled (e : Fin 5 ≃ (Fin 2 ⊕ Unit) ⊕ Fin 2) (u : U₃) :
    located (cut κ e) (relabel tripled u) =
      located (PrimeGates.active κ (e.trans (Equiv.sumAssoc _ _ _))) u := by
  apply Subtype.ext
  ext x y
  change factor (cut κ e) (relabel tripled u).val x y = factor (PrimeGates.active κ _) u.val x y
  rw [factor_entry, factor_entry, relabel_apply]
  rfl

/-- The phase rotation on the third of three chosen sites is one of the letters. -/
theorem active_phase (e : Slot) :
    ∃ s : Spot, located (PrimeGates.active κ e) (relabel truths CSSGates.phase3) = turned s := by
  let e₀ : Spot := Fintype.equivOfCardEq (by decide)
  let i : Fin 5 := e.symm (.inr (.inl ()))
  let s : Spot := (Equiv.swap i (e₀.symm (.inl ()))).trans e₀
  have hs : s.symm (.inl ()) = i :=
    Equiv.swap_apply_right i (e₀.symm (.inl ()))
  have hf {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (c : (Fin 5 → κ) ≃ A × B) (d : A → ℂ) :
      factor c (Matrix.diagonal d) = Matrix.diagonal fun x => d (c x).1 := by
    ext x y
    rw [factor_entry, Matrix.diagonal_apply, Matrix.diagonal_apply]
    have h : x = y ↔ (c x).1 = (c y).1 ∧ (c x).2 = (c y).2 :=
      c.injective.eq_iff.symm.trans Prod.ext_iff
    split_ifs <;> grind
  have hd : (relabel truths CSSGates.phase3).val =
      Matrix.diagonal fun x : T => if x.2 = 0 then (1 : ℂ) else Complex.I := by
    rw [relabel_apply, CSSGates.phase3_diagonal, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext x
    have h : ∀ a : κ, truth a = true ↔ ¬ a = 0 := by decide
    change (if truth x.2 = true then Complex.I else 1) = _
    simp only [h, ite_not]
  refine ⟨s, Subtype.ext ?_⟩
  change factor (PrimeGates.active κ e) (relabel truths CSSGates.phase3).val =
    factor (cut Q₂ s) (Matrix.diagonal quarterPhase)
  rw [hd, hf]
  refine Eq.trans ?_ (hf (cut κ s) _).symm
  congr 1
  funext x
  change (if x i = 0 then (1 : ℂ) else Complex.I) =
    if x (s.symm (.inl ())) = 0 then 1 else Complex.I
  rw [hs]

/-- The letters are closed under inverses and generate a projectively dense group. -/
theorem letters_universal : Universal letters := by
  refine ⟨letters_inverse, ?_⟩
  have hs : Universal seeded := (CSSGates.universal.relabeling truths).relabeling tripled
  have h := (hs.extension (I := Fin 5) (C := Fin 2) (Fintype.equivOfCardEq (by decide))).projective
  apply h.mono
  let K : Subgroup (Matrix.unitaryGroup (Fin 5 → κ) ℂ) :=
    Subgroup.closure (letters ∪ ScalarSet (Fin 5 → κ))
  change Subgroup.closure _ ≤ K
  rw [Subgroup.closure_le]
  rintro _ (⟨e, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩ | h)
  · rw [located_tripled]
    let a : Slot := e.trans (Equiv.sumAssoc _ _ _)
    have hm := seeds (K := K.comap (located (PrimeGates.active κ a)))
      (fun g => Subgroup.subset_closure (.inl (.inl (.inl (.inl ⟨(a, g), rfl⟩))))) (by
        obtain ⟨s, hs⟩ := active_phase a
        rw [Subgroup.mem_comap, hs]
        exact Subgroup.subset_closure (.inl (.inr (.inl ⟨s, rfl⟩))))
    rcases hu with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact hm x
    change relabel truths (CSSGates.matrix x)⁻¹ ∈ K.comap (located (PrimeGates.active κ a))
    rw [map_inv]
    exact Subgroup.inv_mem _ (hm x)
  exact Subgroup.subset_closure (.inr h)

theorem cssSetUp_valid : cssSetUp.Valid :=
  ⟨inferInstanceAs (Nontrivial (ZMod 2)), inferInstanceAs (Nontrivial (Fin 5)), letters_universal⟩

/-- Every letter is a gate of the target alphabet. -/
theorem cssSetUp_letters : Letters (alphabet cssSetUp) cssSetUp :=
  fun u => Alphabet.contains_self (alphabet cssSetUp) (.apply u)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.CSSBase
