/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Subspaces.Bridge
import FTQCLean.FT.AharonovBenOr.Density.Subspaces.TwoQudits
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Placement
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The commutators in the universality proof for polynomial codes

Lemmas 6, 7 and 8 of the paper, about the gate `Q_i` that multiplies `|i⟩` by `w = exp (2πi/p)`:

* `Q_i` and its inverse are products of the gates on three qudits (`lemma6`);
* the commutators `X_i = H Q_i H⁻¹ Q_i⁻¹` and `Y_i = H Q_i⁻¹ H⁻¹ Q_i` are the identity on the
  orthogonal complement of a plane `S_i` (`lemma7`);
* for `p > 3` their eigenvalues on `S_i` are not roots of unity (`lemma8`).

The paper proves Lemma 8 with cyclotomic fields and Galois theory. Here the sum of the two
eigenvalues is `(w + w⁻¹) + (2 - w - w⁻¹) / p`, and this is not an algebraic integer for `p > 3`,
because `p` is a unit times `(1 - w) ^ (p - 1)`.

Theorem 10 is proved in `Gates/Prime/Universality.lean` by another route and does not use this
module.

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Section 6, Lemmas 6, 7 and 8.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeCommutators

noncomputable section

open PrimeGates PolynomialDensity LevelReduction ClosedSubgroupTangent SubspaceDensity
open TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

theorem root_pow : root p ^ p = 1 := by
  rw [root, ← AddChar.map_nsmul_eq_pow]
  simp [AddChar.map_zero_eq_one]

theorem root_primitive : IsPrimitiveRoot (root p) p :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime root_pow fun h => one_ne_zero (α := F)
    (QuditPauli.phaseChar_injective p (h.trans (AddChar.map_zero_eq_one _).symm)))

theorem root_norm : ‖root p‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one root_pow (Fact.out : p.Prime).ne_zero

/-- The gate `Q_i`, or its inverse for the inverse root. -/
def flag (i : ZMod p) (w : ℂ) (h : ‖w‖ = 1) : unitaryGroup (ZMod p) ℂ := axis i w h

/-!
## Lemma 6
-/

section

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The diagonal matrix with entries `d` is in the group. -/
def Diag (K : Subgroup (unitaryGroup N ℂ)) (d : N → ℂ) : Prop :=
  ∃ g ∈ K, (g : Matrix N N ℂ) = diagonal d

variable {K : Subgroup (unitaryGroup N ℂ)} {d d' : N → ℂ}

theorem Diag.mul (h : Diag K d) (h' : Diag K d') : Diag K fun x => d x * d' x := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := h'
  exact ⟨g * g', K.mul_mem hg hg', by rw [UnitaryGroup.mul_val, e, e', diagonal_mul_diagonal]⟩

theorem Diag.permute (h : Diag K d) {e : Equiv.Perm N} (he : permutation e ∈ K) :
    Diag K (d ∘ e.symm) := by
  obtain ⟨g, hg, hd⟩ := h
  refine ⟨_, K.mul_mem (K.mul_mem he hg) (K.inv_mem he), ?_⟩
  change (permutation e : Matrix N N ℂ) * g * (permutation e : Matrix N N ℂ)ᴴ = _
  ext x y
  rw [permute_entry, hd]
  simp [diagonal_apply]

end

theorem packed_diagonal {g : unitaryGroup (F × F) ℂ} {d : F × F → ℂ}
    (h : (g : Matrix (F × F) (F × F) ℂ) = diagonal d) :
    (packed g : Matrix T T ℂ) = diagonal fun t => d t.1 := by
  ext ⟨x, a⟩ ⟨y, b⟩
  change factor (Equiv.refl T) g.val (x, a) (y, b) = _
  rw [factor_entry, h]
  change (if a = b then diagonal d x y else 0) = _
  simp only [diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem phase_diag {K : Subgroup (unitaryGroup T ℂ)} (hK : ∀ g : Basic p, primitive g ∈ K)
    (c : F) : Diag K fun t => QuditPauli.phaseChar p (c * t.1.2) :=
  ⟨packed (phase c), hK (.phase c), packed_diagonal (g := phase c)
    (d := fun x => QuditPauli.phaseChar p (c * x.2)) rfl⟩

theorem Diag.exchange {K : Subgroup (unitaryGroup T ℂ)} (hK : ∀ g : Basic p, primitive g ∈ K)
    {d : F → F → ℂ} (h : Diag K fun t => d t.1.1 t.1.2) : Diag K fun t => d t.1.2 t.1.1 :=
  h.permute (hK .swapXY)

theorem Diag.shift {K : Subgroup (unitaryGroup T ℂ)} (hK : ∀ g : Basic p, primitive g ∈ K)
    {d : F → F → ℂ} (h : Diag K fun t => d t.1.1 t.1.2) (f : F → F) :
    Diag K fun t => d (t.1.1 - f t.1.2) t.1.2 := by
  have h' := h.permute ((elementary hK).row f)
  have he (t : T) : (slide f).symm t = ((t.1.1 - f t.1.2, t.1.2), t.2) := by
    rw [Equiv.symm_apply_eq]
    change t = ((t.1.1 - f t.1.2 + f t.1.2, t.1.2), t.2)
    rw [sub_add_cancel]
  simpa only [Function.comp_def, he] using h'

/-- The phase of the second qudit conditioned on the first, as a commutator. -/
theorem flag_diag {K : Subgroup (unitaryGroup T ℂ)} (hK : ∀ g : Basic p, primitive g ∈ K)
    (i : F) : Diag K fun t => if t.1.1 = i then root p else 1 := by
  have h₁ (c : F) : Diag K fun t => QuditPauli.phaseChar p (c * t.1.1) :=
    Diag.exchange hK (d := fun _ y => QuditPauli.phaseChar p (c * y)) (phase_diag hK c)
  have h₂ := Diag.shift hK (d := fun x _ => QuditPauli.phaseChar p (1 * x)) (h₁ 1)
    (fun y => if y = i then -1 else 0)
  have h₃ : Diag K fun t => if t.1.2 = i then root p else 1 := by
    convert (h₁ (-1)).mul h₂ using 2 with t
    rw [← AddChar.map_add_eq_mul, root]
    split_ifs <;> simp [AddChar.map_zero_eq_one]
  exact Diag.exchange hK (d := fun _ y => if y = i then root p else 1) h₃

/-- Lemma 6 of Aharonov and Ben-Or. The gate `Q_i` on the first of three qudits is in the group
generated by the gates. So is its inverse, since this is a group. -/
theorem lemma6 (i : ZMod p) : packed (TwoQudits.onFirst (ZMod p) (flag i (root p) root_norm)) ∈
    Subgroup.closure (Set.range (primitive (p := p))) := by
  obtain ⟨g, hg, hd⟩ := flag_diag (K := Subgroup.closure (Set.range (primitive (p := p))))
    (fun g => Subgroup.subset_closure ⟨g, rfl⟩) i
  have h := packed_diagonal (TwoQudits.onFirst_phase (Q := F) i (root p) root_norm)
  exact (Subtype.ext (h.trans hd.symm)) ▸ hg

/-!
## Lemma 7
-/

section

/-- The one-qudit Fourier gate. -/
def wave (p : ℕ) [Fact p.Prime] : unitaryGroup (ZMod p) ℂ :=
  ⟨weightedFourier p 1, weightedFourier_unitary _ _⟩

/-- The commutator `H Q H⁻¹ Q⁻¹` for the gate `Q` that multiplies `|i⟩` by `w`. This is `X_i` for
`w = exp (2πi/p)` and `Y_i` for the inverse. -/
def loop (i : ZMod p) (w : ℂ) (h : ‖w‖ = 1) : unitaryGroup (ZMod p) ℂ :=
  wave p * flag i w h * (wave p)⁻¹ * (flag i w h)⁻¹

/-- The second vector that spans the plane. -/
def ray (i : ZMod p) : ZMod p → ℂ := fun b => if b = i then 0 else QuditPauli.phaseChar p (i * b)

/-- The plane `S_i`. -/
def flat (i : ZMod p) : Submodule ℂ (ZMod p → ℂ) := Submodule.span ℂ {Pi.single i 1, ray i}

variable {i : ZMod p} {v : ZMod p → ℂ} {w : ℂ}

local notation "H" => (wave p : Matrix (ZMod p) (ZMod p) ℂ)

theorem wave_entry (b i : ZMod p) : H b i = amplitude p * QuditPauli.phaseChar p (i * b) := by
  change weightedFourier p 1 b i = _
  rw [weightedFourier_apply, amplitude, Units.val_one, one_mul, mul_comm b]

omit [Fact p.Prime] in
theorem amplitude_star : star (amplitude p) = amplitude p := by simp [amplitude]

theorem back (i : ZMod p) (v : ZMod p → ℂ) : (Hᴴ *ᵥ v) i = amplitude p *
    (star (QuditPauli.phaseChar p (i * i)) * v i + star (ray i) ⬝ᵥ v) := by
  rw [mulVec, dotProduct, dotProduct, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => star (ray i) j * v j) (mem_univ i), mul_add, mul_add, mul_sum]
  simp only [conjTranspose_apply, wave_entry, star_mul', amplitude_star, Pi.star_apply]
  rw [show ray i i = 0 from ite_eq_left rfl, star_zero, zero_mul, mul_zero, zero_add, mul_assoc]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [ray, ite_eq_right (ne_of_mem_erase hj), mul_assoc]

theorem flag_mulVec (h : ‖w‖ = 1) (v : ZMod p → ℂ) :
    (flag i w h : Matrix (ZMod p) (ZMod p) ℂ) *ᵥ v = v + ((w - 1) * v i) • Pi.single i 1 := by
  funext x
  change (diagonal (mark i w) *ᵥ v) x = _
  rw [mulVec_diagonal, mark, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = i
  · subst hx
    simp
    ring
  · simp [hx]

theorem flag_inv (h : ‖w‖ = 1) (h' : ‖w⁻¹‖ = 1) : (flag i w h)⁻¹ = flag i w⁻¹ h' := by
  have hw : w ≠ 0 := fun h₀ => by simp [h₀] at h
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  change diagonal (mark i w) * diagonal (mark i w⁻¹) = 1
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rw [mark, mark]
  split_ifs
  · exact mul_inv_cancel₀ hw
  · exact one_mul 1

/-- The commutator as a sum of the identity and two operators of rank one. -/
theorem loop_mulVec (h : ‖w‖ = 1) (v : ZMod p → ℂ) :
    (loop i w h : Matrix (ZMod p) (ZMod p) ℂ) *ᵥ v = v + ((w⁻¹ - 1) * v i) • Pi.single i 1 +
      ((w - 1) * ((Hᴴ *ᵥ v) i + (w⁻¹ - 1) * v i * star (H i i))) • (H).col i := by
  have h' : ‖w⁻¹‖ = 1 := by rw [norm_inv, h, inv_one]
  have hu : H * Hᴴ = 1 := mem_unitaryGroup_iff.mp (wave p).property
  change (H * (flag i w h : Matrix (ZMod p) (ZMod p) ℂ) * Hᴴ *
    ((flag i w h)⁻¹ : unitaryGroup (ZMod p) ℂ).val) *ᵥ v = _
  rw [flag_inv h h', ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, flag_mulVec h' v,
    flag_mulVec h, mulVec_add H, mulVec_mulVec, hu, one_mulVec, mulVec_smul, mulVec_single_one,
    mulVec_add, mulVec_smul, mulVec_single_one]
  simp [conjTranspose_apply]

/-- Lemma 7 of Aharonov and Ben-Or. The commutators `X_i` and `Y_i` are the identity on the
orthogonal complement of `S_i`. The statement is for the commutator with any `w` of norm one:
`X_i` is the case `w = exp (2πi/p)`, and `Y_i` the case of its inverse. -/
theorem lemma7 (h : ‖w‖ = 1) (hv : Perp (flat i) v) :
    (loop i w h : Matrix (ZMod p) (ZMod p) ℂ) *ᵥ v = v := by
  have h₁ : v i = 0 := by
    simpa [Pi.star_single] using hv (Pi.single i 1) (Submodule.subset_span (.inl rfl))
  have h₂ : star (ray i) ⬝ᵥ v = 0 := hv _ (Submodule.subset_span (.inr rfl))
  rw [loop_mulVec, back, h₁, h₂]
  simp

/-- `Y_i` is the commutator with the inverse root. -/
theorem loop_inverse (h : ‖w‖ = 1) (h' : ‖w⁻¹‖ = 1) :
    loop i w⁻¹ h' = wave p * (flag i w h)⁻¹ * (wave p)⁻¹ * flag i w h := by
  rw [loop, ← flag_inv h h', inv_inv]

end

/-!
## Lemma 8
-/

section

/-- For `p > 3` the sum of the eigenvalues of the commutators is not an algebraic integer. -/
theorem trace_not_integral (hp : 3 < p) {w : ℂ} (hw : IsPrimitiveRoot w p) :
    ¬IsIntegral ℤ (w + w⁻¹ + (2 - w - w⁻¹) / p) := by
  intro h
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw₀ : w ≠ 0 := hw.ne_zero (by omega)
  have hi : IsIntegral ℤ w := hw.isIntegral (by omega)
  have hi' : IsIntegral ℤ w⁻¹ := hw.inv.isIntegral (by omega)
  have hy : IsIntegral ℤ ((2 - w - w⁻¹) / p) := by
    have := (h.sub hi).sub hi'
    rwa [show w + w⁻¹ + (2 - w - w⁻¹) / p - w - w⁻¹ = (2 - w - w⁻¹) / p by ring] at this
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let u : ℂ := ∏ k ∈ range (2 * m), ∑ j ∈ range (k + 1), w ^ j
  have hu : IsIntegral ℤ u :=
    IsIntegral.prod _ fun k _ => IsIntegral.sum _ fun j _ => hi.pow j
  have he : (1 - w) ^ (2 * m) * u = p := by
    have h₁ := IsPrimitiveRoot.prod_one_sub_pow_eq_order (hm ▸ hw : IsPrimitiveRoot w (2 * m + 1))
    rw [hm, Nat.cast_add_one, ← h₁, show (1 - w) ^ (2 * m) = ∏ _k ∈ range (2 * m), (1 - w) by simp,
      ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => mul_neg_geom_sum w (k + 1)
  have hz : IsIntegral ℤ ((-w * ((2 - w - w⁻¹) / p)) ^ m * u) :=
    ((hi.neg.mul hy).pow m).mul hu
  have h₂ : -w * ((2 - w - w⁻¹) / p) = (1 - w) ^ 2 / p := by
    field_simp
    ring
  have h₃ : (-w * ((2 - w - w⁻¹) / p)) ^ m * u = algebraMap ℚ ℂ ((p : ℚ) / p ^ m) := by
    rw [h₂, div_pow, ← pow_mul, div_mul_eq_mul_div, he]
    simp
  rw [h₃] at hz
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp hz)
  have hp₁ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₄ : (n * p ^ m : ℤ) = p := by
    have : (n : ℚ) * p ^ m = p := by
      rw [show (n : ℚ) = (p : ℚ) / p ^ m from hn, div_mul_cancel₀ _ (pow_ne_zero _ hp₁)]
    exact_mod_cast this
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have h₅ : (n * p ^ r * p : ℤ) = 1 := by
    have hp₂ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    refine mul_right_cancel₀ hp₂ ?_
    rw [one_mul]
    linear_combination h₄
  have h₆ : (p : ℤ) ∣ 1 := ⟨n * p ^ r, by rw [← h₅]; ring⟩
  have := Int.le_of_dvd one_pos h₆
  omega

variable {i : ZMod p} {v : ZMod p → ℂ} {w : ℂ}

local notation "H" => (wave p : Matrix (ZMod p) (ZMod p) ℂ)

/-- The characteristic polynomial of the commutators on `S_i`. -/
theorem loop_char (h : ‖w‖ = 1) (hv : v ∈ flat i) (hv₀ : v ≠ 0) {z : ℂ}
    (he : (loop i w h : Matrix (ZMod p) (ZMod p) ℂ) *ᵥ v = z • v) :
    z ^ 2 - (w + w⁻¹ + (2 - w - w⁻¹) / p) * z + 1 = 0 := by
  have hw : w ≠ 0 := fun h₀ => by simp [h₀] at h
  have hu : Hᴴ * H = 1 := mem_unitaryGroup_iff'.mp (wave p).property
  set a := v i
  set b := (Hᴴ *ᵥ v) i
  set c := H i i
  have hc : c * star c = (p : ℂ)⁻¹ := by
    have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h₁ := FieldGate.phase_norm (i * i)
    have h₂ := amplitude_square (p := p)
    refine eq_inv_of_mul_eq_one_right ?_
    simp only [c, wave_entry, star_mul', amplitude_star]
    linear_combination h₂ + (p : ℂ) * (amplitude p * amplitude p) * h₁
  rw [loop_mulVec] at he
  have h₁ : a + (w⁻¹ - 1) * a + (w - 1) * (b + (w⁻¹ - 1) * a * star c) * c = z * a := by
    have := congrFun he i
    simpa [a, b, c, mul_assoc] using this
  have h₂ : b + (w⁻¹ - 1) * a * star c + (w - 1) * (b + (w⁻¹ - 1) * a * star c) = z * b := by
    have := congrFun (congrArg (Hᴴ *ᵥ ·) he) i
    have h₃ : (Hᴴ *ᵥ (H).col i) i = 1 := by
      change (Hᴴ * H) i i = 1
      rw [hu, one_apply_eq]
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, h₃, mulVec_single_one,
      smul_eq_mul] at this
    simpa [a, b, c, conjTranspose_apply] using this
  have h₀ : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h₀
    push Not at h₀
    have h₃ : star (ray i) ⬝ᵥ v = 0 := by
      have h₄ := (back i v).symm.trans h₀.2
      rw [show v i = 0 from h₀.1, mul_zero, zero_add] at h₄
      refine (mul_eq_zero.mp h₄).resolve_left fun h₅ => ?_
      have := amplitude_square (p := p)
      simp [h₅] at this
    refine dot_self_ne hv₀ ?_
    have h₄ (x : ZMod p → ℂ) (hx : x ∈ flat i) : star x ⬝ᵥ v = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · simpa [Pi.star_single] using h₀.1
        · exact h₃
      | zero => simp
      | add x y _ _ hx hy => rw [star_add, add_dotProduct, hx, hy, add_zero]
      | smul c x _ hx => rw [star_smul, smul_dotProduct, hx, smul_zero]
    exact h₄ v hv
  have hq : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  rw [div_eq_mul_inv]
  generalize w⁻¹ = q at *
  generalize (p : ℂ)⁻¹ = r at *
  rcases h₀ with h₀ | h₀
  · refine (mul_eq_zero.mp ?_).resolve_right h₀
    linear_combination (w - z) * (h₁ - (w - 1) * (q - 1) * a * hc) -
      (w - 1) * c * (h₂ - a * star c * hq) - (w - 1) ^ 2 * a * hc +
      a * (-1 + r * (z - w + 1)) * hq
  · refine (mul_eq_zero.mp ?_).resolve_right h₀
    linear_combination (q + (w - 1) * (q - 1) * r - z) * (h₂ - a * star c * hq) -
      (1 - w) * star c * (h₁ - (w - 1) * (q - 1) * a * hc) - (w - 1) ^ 2 * b * hc +
      b * (-1 + r * (z - w + 1)) * hq

/-- Lemma 8 of Aharonov and Ben-Or. For `p > 3` the eigenvalues of `X_i` and `Y_i` on `S_i` are not
roots of unity. The statement is for the commutator with any primitive root `w`: `X_i` is the case
`w = exp (2πi/p)`, and `Y_i` the case of its inverse. -/
theorem lemma8 (hp : 3 < p) (hw : IsPrimitiveRoot w p) (h : ‖w‖ = 1) (hv : v ∈ flat i)
    (hv₀ : v ≠ 0) {z : ℂ} (he : (loop i w h : Matrix (ZMod p) (ZMod p) ℂ) *ᵥ v = z • v)
    {n : ℕ} (hn : 0 < n) : z ^ n ≠ 1 := by
  intro h₁
  have hz : z ≠ 0 := fun h₀ => by simp [h₀, hn.ne'] at h₁
  have h₂ := loop_char h hv hv₀ he
  refine trace_not_integral hp hw ?_
  have h₃ : w + w⁻¹ + (2 - w - w⁻¹) / p = z + z⁻¹ := by
    refine mul_right_cancel₀ hz ?_
    rw [add_mul z, inv_mul_cancel₀ hz]
    linear_combination -h₂
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hn (h₁ ▸ isIntegral_one)
  have hi' : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hn (by rw [inv_pow, h₁, inv_one]
                                                          exact isIntegral_one)
  rw [h₃]
  exact hi.add hi'

end

end

end FTQCLean.AharonovBenOr.PrimeCommutators
