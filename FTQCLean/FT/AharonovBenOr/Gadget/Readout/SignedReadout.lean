/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedExpansion
import FTQCLean.FT.AharonovBenOr.Network.Channel.DiamondNorm
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryError
import FTQCLean.Circuit.DecodedTraceReadout
import FTQCLean.FT.Location.Basic
import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Readout under coherent noise

Signed operator expansions for the output and for the readout, the scalar threshold calculation, and
examples with coherent rotations.
-/

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.SignedClock

noncomputable section

/-!
## Propagation of one local channel identity through a Kraus circuit

The four compared channels can carry different environment labels.
The equality is on matrix units, hence on superoperators, including
off-diagonal inputs. A tensor product preserves it when at most one
factor uses the selected physical occurrence. Serial composition has
the same requirement.
-/

section

/-- If the selected occurrence is outside this subcircuit, all four
amplitudes agree. Otherwise they obey the specified difference. -/
structure Entry (P : Prop) (δ : ℝ) (u : Mode → ℂ) : Prop where
  diff : u .actual - u .ideal = (δ : ℂ) * (u .plus - u .minus)
  fixed : ¬P → ∀ t, u t = u .ideal

variable {P Q : Prop} {δ : ℝ} {u v : Mode → ℂ}

theorem Entry.const (P : Prop) (δ : ℝ) (c : ℂ) : Entry P δ (fun _ => c) :=
  ⟨by simp, fun _ _ => rfl⟩

theorem Entry.extend (h : Entry P δ u) (hp : P → Q) : Entry Q δ u :=
  ⟨h.diff, fun hn => h.fixed (mt hp hn)⟩

theorem Entry.sum {J : Type} (S : Finset J) (f : J → Mode → ℂ)
    (h : ∀ i ∈ S, Entry P δ (f i)) : Entry P δ (fun t => ∑ i ∈ S, f i t) := by
  constructor
  · rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i hi => (h i hi).diff
  · exact fun hn t => sum_congr rfl fun i hi => (h i hi).fixed hn t

theorem Entry.mul (hu : Entry P δ u) (hv : Entry Q δ v) (hd : P → ¬Q) :
    Entry (P ∨ Q) δ (fun t => u t * v t) := by
  constructor
  · by_cases hp : P
    · simp only [hv.fixed (hd hp)]
      rw [← sub_mul, ← sub_mul, hu.diff, mul_assoc]
    · simp only [hu.fixed hp]
      rw [← mul_sub, ← mul_sub, hv.diff]
      ring
  · intro hn t
    rw [hu.fixed (mt Or.inl hn), hv.fixed (mt Or.inr hn)]

theorem Entry.product {J : Type} [Fintype J] {L : J → Prop} (f : J → Mode → ℂ)
    (h : ∀ j, Entry (L j) δ (f j))
    (hd : ∀ i j, L i → L j → i = j) :
    Entry (∃ i, L i) δ (fun t => ∏ i, f i t) := by
  classical
  by_cases hh : ∃ i, L i
  · obtain ⟨i, hi⟩ := hh
    let c := ∏ j ∈ univ.erase i, f j .ideal
    have he (t : Mode) : ∏ j, f j t = f i t * c := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      refine congrArg (f i t * ·) (prod_congr rfl fun j hj => ?_)
      exact (h j).fixed (fun hj' => (mem_erase.mp hj).1 (hd j i hj' hi)) t
    simp only [he]
    exact ((h i).mul (Entry.const False δ c) (fun _ => id)).extend (fun _ => ⟨i, hi⟩)
  · have he (t : Mode) : ∏ i, f i t = ∏ i, f i .ideal :=
      prod_congr rfl fun i _ => (h i).fixed (fun hi => hh ⟨i, hi⟩) t
    exact ⟨by rw [he .actual, he .plus, he .minus]; simp, fun _ => he⟩

variable {X Y Z : Type} [Fintype X] [DecidableEq X]

/-- Matrix-unit response, with the original input and output types. -/
def Response (P : Prop) (δ : ℝ) (K : Mode → KrausFamily X Y) : Prop :=
  ∀ x x' y y', Entry P δ (fun t => (K t).map (Matrix.single x x' 1) y y')

theorem map_entries (K : KrausFamily X Y) (ρ : Matrix X X ℂ) (y y' : Y) :
    K.map ρ y y' = ∑ x, ∑ x', ρ x x' * K.map (Matrix.single x x' 1) y y' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
  rw [show Matrix.single x x' (ρ x x') = ρ x x' • Matrix.single x x' (1 : ℂ) by simp,
    map_smul]
  rfl

theorem Response.const (P : Prop) (δ : ℝ) (K : KrausFamily X Y) :
    Response P δ (fun _ => K) := fun _ _ _ _ => Entry.const _ _ _

variable {K : Mode → KrausFamily X Y}

theorem Response.extend (h : Response P δ K) (hp : P → Q) : Response Q δ K :=
  fun _ _ _ _ => (h _ _ _ _).extend hp

theorem Response.output (h : Response P δ K) (ρ : Matrix X X ℂ) (y y' : Y) :
    Entry P δ (fun t => (K t).map ρ y y') := by
  simp only [map_entries _ ρ]
  apply Entry.sum _ _ fun x _ => ?_
  apply Entry.sum _ _ fun x' _ => ?_
  exact ((Entry.const False δ (ρ x x')).mul (h x x' y y') False.elim).extend
    (Or.resolve_left · id)

theorem Response.comp [Fintype Y] [DecidableEq Y] {L : Mode → KrausFamily Y Z}
    (h : Response P δ K) (g : Response Q δ L) (hd : P → ¬Q) :
    Response (P ∨ Q) δ (fun t => (L t).comp (K t)) := by
  intro x x' z z'
  simp only [KrausFamily.map_comp, map_entries (L _) ((K _).map _)]
  apply Entry.sum _ _ fun y _ => ?_
  apply Entry.sum _ _ fun y' _ => ?_
  exact (h x x' y y').mul (g y y' z z') hd

theorem Response.reindex {U V : Type} [Fintype U] [DecidableEq U] (h : Response P δ K)
    (a : U ≃ X) (b : V ≃ Y) :
    Response P δ (fun t => (K t).reindex a b) := by
  intro x x' y y'
  have he := h (a x) (a x') (b y) (b y')
  simp only [KrausFamily.map_matrixUnit_apply] at he ⊢
  exact he

theorem pi_entry {J : Type} [Fintype J] [DecidableEq J] (D : J → KrausFamily X Y)
    (x x' : J → X) (y y' : J → Y) :
    (KrausFamily.pi D).map (Matrix.single x x' 1) y y' =
      ∏ i, (D i).map (Matrix.single (x i) (x' i) 1) (y i) (y' i) := by
  simp only [KrausFamily.map_matrixUnit_apply]
  change (∑ j : ∀ i, (D i).Index, (∏ i, (D i).op (j i) (y i) (x i)) *
    star (∏ i, (D i).op (j i) (y' i) (x' i))) = _
  simp only [star_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => (D i).op j (y i) (x i) *
    star ((D i).op j (y' i) (x' i))).symm

theorem Response.parallel {J : Type} [Fintype J] [DecidableEq J] {L : J → Prop}
    (D : J → Mode → KrausFamily X Y) (h : ∀ j, Response (L j) δ (D j))
    (hd : ∀ i j, L i → L j → i = j) :
    Response (∃ i, L i) δ (fun t => KrausFamily.pi (fun i => D i t)) := by
  intro x x' y y'
  simp only [pi_entry]
  exact Entry.product _ (fun j => h j (x j) (x' j) (y j) (y' j)) hd

theorem Response.readout [Fintype Y] {O : Type} [DecidableEq O] (h : Response P δ K)
    (ρ : Matrix X X ℂ) (read : Y → O) :
    let out t := SupportedChannel.born read ((K t).map ρ)
    out .actual - out .ideal = δ • (out .plus - out .minus) := by
  intro out
  funext o
  have he := (Entry.sum (univ.filter fun y => read y = o)
    (fun y t => (K t).map ρ y y) (fun y _ => h.output ρ y y)).diff
  simpa only [out, SupportedChannel.born, SupportedChannel.mass, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re he

end

/-!
## An exact signed comparison for coherent rotations

For any skew-adjoint unitary J, rotate by aI + bJ with
a² + b² = 1 and 0 ≤ b ≤ 1. The channel difference from the identity
is exactly b times a difference of two other unitary channels.
Both comparison channels are constructed, including the endpoints.
-/

structure Turn where
  sine : ℝ
  nonneg : 0 ≤ sine
  le_one : sine ≤ 1

structure Axis (X : Type) [Fintype X] [DecidableEq X] where
  J : Matrix X X ℂ
  skew : Jᴴ = -J
  unitary : Jᴴ * J = 1

def quarter : Matrix Bool Bool ℂ := Matrix.of fun i j =>
  if i = j then 0 else if i then 1 else -1

def bitAxis : Axis Bool where
  J := quarter
  skew := by
    ext x y
    cases x <;> cases y <;> simp [quarter]
  unitary := by
    ext x y
    cases x <;> cases y <;> simp [quarter, Matrix.mul_apply]

def siteAxis {I : Type} [Fintype I] [DecidableEq I] (i : I) : Axis (I → Bool) where
  J := ManyBody.placeAt (X := fun _ : I => Bool) i bitAxis.J
  skew := by
    rw [← ManyBody.placeAt_conjTranspose, bitAxis.skew, ManyBody.placeAt_neg]
  unitary := by
    rw [← ManyBody.placeAt_conjTranspose, ← ManyBody.placeAt_mul, bitAxis.unitary,
      ManyBody.placeAt_one]

namespace Turn

variable (q : Turn)

def c : ℝ := Real.sqrt ((1 - q.sine) / 2)

def d : ℝ := Real.sqrt ((1 + q.sine) / 2)

def cosine : ℝ := 2 * q.c * q.d

theorem sq_c : q.c ^ 2 = (1 - q.sine) / 2 :=
  Real.sq_sqrt (by linarith [q.le_one])

theorem sq_d : q.d ^ 2 = (1 + q.sine) / 2 :=
  Real.sq_sqrt (by linarith [q.nonneg])

theorem circle : q.cosine ^ 2 + q.sine ^ 2 = 1 := by
  rw [cosine, mul_pow, mul_pow, sq_c, sq_d]
  ring

def x : Mode → ℝ
  | .ideal => 1
  | .actual => q.cosine
  | .plus => q.c
  | .minus => q.d

def y : Mode → ℝ
  | .ideal => 0
  | .actual => q.sine
  | .plus => q.d
  | .minus => -q.c

theorem pair (u : Mode) : q.x u ^ 2 + q.y u ^ 2 = 1 := by
  cases u
  · norm_num [x, y]
  · exact q.circle
  · rw [x, y, sq_c, sq_d]; ring
  · rw [x, y, neg_sq, sq_c, sq_d]; ring

variable {X : Type} [Fintype X] [DecidableEq X] (a : Axis X)

def rotation (u : Mode) : Matrix X X ℂ := (q.x u : ℂ) • (1 : Matrix X X ℂ) +
  (q.y u : ℂ) • a.J

@[simp] theorem ideal : q.rotation a .ideal = 1 := by simp [rotation, x, y]

theorem isometry (u : Mode) : (q.rotation a u)ᴴ * q.rotation a u = 1 := by
  have hh : (q.x u : ℂ) ^ 2 + (q.y u : ℂ) ^ 2 = 1 := by exact_mod_cast q.pair u
  unfold rotation
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, a.unitary,
    smul_smul]
  rw [a.skew, smul_neg]
  rw [mul_comm (q.y u : ℂ) (q.x u : ℂ)]
  rw [← sq, ← sq, add_add_add_comm, add_assoc,
    ← add_assoc (((q.x u : ℂ) * q.y u) • a.J), add_neg_cancel, zero_add,
    ← add_smul, hh, one_smul]

def channel (u : Mode) := KrausFamily.single (q.rotation a u)

theorem tp (u : Mode) : (q.channel a u).IsTP := by
  rw [channel, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, isometry]

private theorem bilinear (w z w' z' : ℂ) :
    let b (u : Mode) := ((q.x u : ℂ) * w + q.y u * z) * ((q.x u : ℂ) * w' + q.y u * z')
    b .actual - b .ideal = (q.sine : ℂ) * (b .plus - b .minus) := by
  have ha : (q.cosine : ℂ) ^ 2 + (q.sine : ℂ) ^ 2 = 1 := by exact_mod_cast q.circle
  have hc : (q.c : ℂ) ^ 2 = (1 - q.sine) / 2 := by exact_mod_cast q.sq_c
  have hd : (q.d : ℂ) ^ 2 = (1 + q.sine) / 2 := by exact_mod_cast q.sq_d
  have hx : (q.cosine : ℂ) = 2 * q.c * q.d := by simp [cosine]
  simp only [x, y, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  linear_combination w * w' * ha -
    (q.sine : ℂ) * (w * w' - z * z') * hc +
    (q.sine : ℂ) * (w * w' - z * z') * hd +
    (q.sine : ℂ) * (w * z' + w' * z) * hx

theorem response : Response True q.sine (q.channel a) := by
  intro i j k l
  refine ⟨?_, fun h => (h trivial).elim⟩
  have hh (t : Mode) : (q.channel a t).map (Matrix.single i j 1) k l =
      q.rotation a t k i * star (q.rotation a t l j) := by
    rw [KrausFamily.map_matrixUnit_apply]
    exact Fintype.sum_unique (ι := Unit) _
  simp only [hh, rotation, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  exact q.bilinear ((1 : Matrix X X ℂ) k i) (a.J k i)
    (star ((1 : Matrix X X ℂ) l j)) (star (a.J l j))

end Turn

end

end FTQCLean.AharonovBenOr.SignedClock

/-!
## Negative control for the signed model

For any positive rotation amplitude the physical one-bit channel
cannot be a mixture with any positive weight on the identity. Test
the output on the zero basis state against a vector perpendicular to
the rotated ket. Every extra Kraus contribution is positive on it.
-/

section

open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.SignedClock.Turn

noncomputable section

variable (q : Turn)

def witness (i : Bool) : ℂ := if i then q.cosine else -q.sine

def test (ρ : Matrix Bool Bool ℂ) : ℝ := (star q.witness ⬝ᵥ (ρ *ᵥ q.witness)).re

def ground : Matrix Bool Bool ℂ := Matrix.single false false 1

theorem test_ground : q.test ground = q.sine ^ 2 := by
  simp [test, witness, ground, Matrix.single_apply, Matrix.mulVec, dotProduct,
    Complex.mul_re]
  ring

theorem test_rotated : q.test ((q.channel bitAxis .actual).map ground) = 0 := by
  have he : star q.witness ⬝ᵥ ((q.channel bitAxis .actual).map ground *ᵥ q.witness) = 0 := by
    simp [channel, KrausFamily.map_single, witness, ground, Matrix.single_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, rotation, x, y,
      bitAxis, quarter, Matrix.one_apply]
    ring
  rw [test, he, Complex.zero_re]

theorem test_nonnegative (K : KrausFamily Bool Bool) : 0 ≤ q.test (K.map ground) := by
  have hg : ground.PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star (Pi.single false (1 : ℂ) : Bool → ℂ)
    have he : ground = Matrix.vecMulVec (Pi.single false (1 : ℂ) : Bool → ℂ)
        (star (Pi.single false (1 : ℂ) : Bool → ℂ)) := by
      ext i j
      cases i <;> cases j <;> simp [ground, Matrix.vecMulVec]
    exact he.symm ▸ h
  exact ((K.map_posSemidef hg).dotProduct_mulVec_nonneg q.witness).1

theorem test_affine (ρ σ : Matrix Bool Bool ℂ) (a b : ℝ) :
    q.test ((a : ℂ) • ρ + (b : ℂ) • σ) = a * q.test ρ + b * q.test σ := by
  simp only [test, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- There is no positive stochastic interpretation with physical
fault rate below one, even allowing an arbitrary CPTP replacement. -/
theorem not_stochastic (hq : 0 < q.sine) {η : ℝ} (hη : 0 ≤ η) (h₁ : η < 1)
    (K : KrausFamily Bool Bool) :
    ¬∀ ρ, (q.channel bitAxis .actual).map ρ =
      ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • K.map ρ := by
  intro h
  have he := q.test_rotated
  rw [h ground, test_affine, test_ground] at he
  have hp := mul_pos (sub_pos.mpr h₁) (pow_pos hq 2)
  exact (ne_of_gt (add_pos_of_pos_of_nonneg hp (mul_nonneg hη (q.test_nonnegative K)))) he

end

end FTQCLean.AharonovBenOr.SignedClock.Turn

end

end

/-!
## An arbitrarily weak rotation separates the noise models

Each positive radius contains a genuine unitary channel which is
outside every stochastic mixture with a positive identity weight.
-/

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable {q a b : ℝ}

open SignedClock

theorem rotation_diamond [Fintype X] [DecidableEq X] (t : Turn) (a : Axis X) :
    Diamond ((t.channel a .actual).map - LinearMap.id) (2 * t.sine) := by
  have he : (t.channel a .actual).map - LinearMap.id =
      (t.sine : ℂ) • ((t.channel a .plus).map - (t.channel a .minus).map) := by
    have hm : (t.channel a .ideal).map = LinearMap.id := by
      apply LinearMap.ext
      intro M
      simp [Turn.channel, KrausFamily.map_single]
    rw [← hm]
    ext M i j
    exact ((t.response a).output M i j).diff
  rw [he]
  have ht := ((Diamond.tp (t.tp a .plus)).sub (Diamond.tp (t.tp a .minus))).scale
    (t.sine : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg t.nonneg, one_add_one_eq_two, mul_comm] at ht
  exact ht

theorem rotations_not_mixtures (hq : 0 < q) :
    ∃ K : KrausFamily Bool Bool, K.IsTP ∧ Diamond (K.map - LinearMap.id) q ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ R : KrausFamily Bool Bool,
        ¬∀ ρ, K.map ρ = ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • R.map ρ := by
  let t : Turn := ⟨min (q / 2) 1, by positivity, min_le_right _ _⟩
  have hp : 0 < t.sine := lt_min (by positivity) zero_lt_one
  have hh : 2 * t.sine ≤ q := by
    have h : t.sine ≤ q / 2 := min_le_left _ _
    linarith
  exact ⟨t.channel bitAxis .actual, t.tp bitAxis .actual,
    (rotation_diamond _ _).mono hh, fun _ h₀ h₁ => t.not_stochastic hp h₀ h₁⟩

end

end FTQCLean.AharonovBenOr.LevelReduction

end

/-!
## Signed quantum output, with spectators and no measurement

The path expansion takes values in matrices, including their
off-diagonal entries. The trace norm is taken on the whole joint system.
-/

section

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology PhysicalClock

noncomputable section

def matrixGauge (u : ℕ) : Gauge (Matrix (Fin u) (Fin u) ℂ) where
  size := traceNorm
  nonneg := traceNorm_nonneg
  zero := traceNorm_zero
  add_le := traceNorm_add_le
  zsmul_le z X := by
    rw [← Int.cast_smul_eq_zsmul ℂ, traceNorm_smul, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

variable {B X Y E : Type} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
  [Fintype E] [DecidableEq E] {m r k u : ℕ}

theorem matrix_le (a : ℝ) (x y : Matrix (Fin u) (Fin u) ℂ) (ha : 0 ≤ a) :
    (matrixGauge u).size (a • (x - y)) ≤
      a * ((matrixGauge u).size x + (matrixGauge u).size y) := by
  change traceNorm ((a : ℂ) • (x - y)) ≤ a * (traceNorm x + traceNorm y)
  rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ha, sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left _ ha
  have he : traceNorm (-y) = traceNorm y := by
    rw [← neg_one_smul ℂ y, traceNorm_smul, norm_neg, norm_one, one_mul]
  exact (traceNorm_add_le x (-y)).trans (by rw [he])

theorem quantum_le (T : (B × Address m r → Mode) → Matrix (Fin u) (Fin u) ℂ)
    (hk : 0 < k) {δ : B × Address m r → ℝ} (h : Difference T δ) (hd : ∀ i, 0 ≤ δ i)
    (hδ : ∀ i, 2 * δ i ≤ limit m) (hρ : ∀ x, (T x).PosSemidef) (ht : ∀ x, (T x).trace = 1)
    (h₀ : classify k (∅ : Finset (B × Address m r)) = ∅)
    (σ : Matrix (Fin u) (Fin u) ℂ)
    (hg : ∀ F, classify k F = ∅ → T (mask (fun _ => .actual) F) = σ) :
    traceNorm (T (fun _ => .actual) - σ) ≤
      (1 + rate m k (limit m) r) ^ Fintype.card B - 1 := by
  have hb (x) : (matrixGauge u).size (T x) ≤ 1 := by
    change traceNorm (T x) ≤ 1
    rw [recoveryTraceNorm_of_posSemidef _ (hρ x), ht, Complex.one_re]
  have hw := bounded_of_difference T (matrixGauge u) h hd (limit_pos m).le zero_le_one hδ
    matrix_le hb
  have he := error_expansion T (fun _ => .actual) (fun F => (classify k F).Nonempty)
    (fun _ _ hFG hh => hh.mono (classify_mono hFG)) (by simp [h₀]) σ
    (fun F hF => hg F (not_nonempty_iff_eq_empty.mp hF))
  change (matrixGauge u).size (T (fun _ => .actual) - σ) ≤ _
  rw [he, ← push_sum _ _ Finset.Nonempty]
  simpa only [mul_one] using (hw.classify zero_le_one (limit_pos m).le (limit_le m)
    ((limit_gain m hk).trans (by norm_num))).nonempty

theorem Response.tensorRight {P : Prop} {δ : ℝ} {K : Mode → KrausFamily X Y}
    (h : Response P δ K) (S : Type) [Fintype S] [DecidableEq S] :
    Response P δ (fun t => (K t).tensorRight S) := by
  rintro ⟨x, i⟩ ⟨x', i'⟩ ⟨y, j⟩ ⟨y', j'⟩
  have hs : single (x, i) (x', i') (1 : ℂ) =
      single x x' (1 : ℂ) ⊗ₖ single i i' (1 : ℂ) := by
    rw [single_kronecker_single, one_mul]
  simp only [hs, KrausFamily.tensorRight, KrausFamily.map_prod, kroneckerMap_apply]
  exact ((h x x' y y').mul (Entry.const False δ _) (fun _ => id)).extend
    (Or.resolve_right · id)

end

end FTQCLean.AharonovBenOr.SignedClock

end

/-!
## Signed good-path readout and total variation

In Section 8.3 of the published Aharonov–Ben-Or proof, physical
fault subsets of a sparse marked set remain sparse. If the physical
good paths have the correct entire output distribution, linearity
places the signed good part on the same one-dimensional line.
The signed bad part is charged by its full output ℓ¹ norm.
-/

section

open Finset
open scoped BigOperators

namespace FTQCLean.SignedExpansion

variable {Out : Type} [Fintype Out]

/-- A signed remainder need not be positive. With normalized actual and
ideal totals, any normalization deficit of the ideal component is
already paid for by the absolute mass of the signed remainder. -/
theorem statDist_le_sum_abs_remainder {actual ideal remainder : Out → ℝ} {a : ℝ}
    (htotal : ∑ o, actual o = 1) (hideal : IsProbDist ideal)
    (hsplit : actual = a • ideal + remainder) :
    statDist actual ideal ≤ ∑ o, |remainder o| := by
  have ha : a - 1 = -(∑ o, remainder o) := by
    rw [hsplit] at htotal
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hideal.sum_eq_one, mul_one] at htotal
    linarith
  have hmass : |a - 1| ≤ ∑ o, |remainder o| := by
    rw [ha, abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hpoint (i : Out) :
      |actual i - ideal i| ≤ |a - 1| * ideal i + |remainder i| := by
    have he : actual i - ideal i = (a - 1) * ideal i + remainder i := by
      rw [hsplit]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    simpa only [abs_mul, abs_of_nonneg (hideal.nonneg i)] using
      abs_add_le ((a - 1) * ideal i) (remainder i)
  have hsum : ∑ i, |actual i - ideal i| ≤ |a - 1| + ∑ i, |remainder i| := by
    calc
      _ ≤ ∑ i, (|a - 1| * ideal i + |remainder i|) := sum_le_sum (fun i _ => hpoint i)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hideal.sum_eq_one, mul_one]
  unfold statDist
  linarith

variable {Loc : Type} [Fintype Loc] [DecidableEq Loc]
  {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module ℝ (Slot l)]
  {W : Type} [AddCommGroup W] [Module ℝ W]

/-- Conditional linear-readout form of the general-noise threshold
argument. The concrete program still must supply physical good-path
correctness and a bound on the signed bad operator sum. -/
theorem statDist_le_observed_bad_sum
    (eval : MultilinearMap (RingHom.id ℝ) Slot W) (observe : W →ₗ[ℝ] (Out → ℝ))
    (scale : Loc → ℝ) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (p : Out → ℝ)
    (hp : IsProbDist p) (htotal : ∑ o, observe (eval actual) o = 1)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, observe (eval (S.piecewise actual ideal)) = p) :
    statDist (observe (eval actual)) p ≤
      ∑ o, |observe (∑ F ∈ goodᶜ, eval (markedInput scale ideal actual F)) o| :=
  statDist_le_sum_abs_remainder htotal hp
    (observe_eq_good_add_bad eval observe scale ideal actual good p hdown hgood)

end FTQCLean.SignedExpansion

end

/-!
## General-noise decoded accuracy from a signed operator remainder

Under the physical good-path hypothesis, a trace-norm bound on the
signed bad part controls the entire decoded output law. This is the
final trace-to-probability step of the general-noise argument.
-/

section

open Matrix Finset
open scoped BigOperators
open FTQCLean.Readout

namespace FTQCLean.SignedExpansion

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : Nat}

/-- If the original and ideal outputs are normalized, the trace norm
of the signed bad output bounds the total variation of the decoded
readouts. The exact good-path premise is made on genuine physical
histories, not on their signed linear combinations. -/
theorem statDist_decodedDiagonal_le_bad_traceNorm
    {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module ℝ (Slot l)]
    (eval : MultilinearMap (RingHom.id ℝ) Slot (Matrix (Fin n) (Fin n) ℂ))
    (decode : Fin n → Out) (scale : Loc → ℝ) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (p : Out → ℝ)
    (hp : IsProbDist p) (htrace : (eval actual).trace.re = 1)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, decodedDiagonal decode (eval (S.piecewise actual ideal)) = p) :
    statDist (decodedDiagonal decode (eval actual)) p ≤
      (∑ F ∈ goodᶜ, eval (markedInput scale ideal actual F)).traceNorm := by
  have htotal : ∑ o, decodedDiagonal decode (eval actual) o = 1 :=
    (decodedDiagonal_sum decode _).trans htrace
  exact (statDist_le_observed_bad_sum eval (decodedDiagonal decode) scale ideal actual good
    p hp htotal hdown hgood).trans (sum_abs_decodedDiagonal_le_traceNorm decode _)

/-- Source-facing formulation for a circuit with a genuine location
semantics. The exact good-history theorem is expressed using the
circuit's own support and physical-operation predicates. The latter
exclude zero and other non-normalized operators in the span. -/
theorem statDist_locCircuit_le_bad_traceNorm
    {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module ℝ (Slot l)]
    (C : LocCircuit ℝ Slot (Matrix (Fin n) (Fin n) ℂ))
    (decode : Fin n → Out) (scale : Loc → ℝ) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (p : Out → ℝ)
    (hp : IsProbDist p) (htrace : (C.eval actual).trace.re = 1)
    (hideal : ∀ l, ideal l ∈ C.good l) (physical : ∀ l, Set (Slot l))
    (hphysIdeal : ∀ l, ideal l ∈ physical l) (hphysActual : ∀ l, actual l ∈ physical l)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, ∀ f, C.Supported S f → (∀ l, f l ∈ physical l) →
      decodedDiagonal decode (C.eval f) = p) :
    statDist (decodedDiagonal decode (C.eval actual)) p ≤
      (∑ F ∈ goodᶜ, C.eval (markedInput scale ideal actual F)).traceNorm :=
  statDist_decodedDiagonal_le_bad_traceNorm C.eval decode scale ideal actual good p
    hp htrace hdown (fun S hS =>
      hgood S hS _ (C.supported_piecewise S actual hideal) (fun l => by
        by_cases hl : l ∈ S
        · simpa [hl] using hphysActual l
        · simpa [hl] using hphysIdeal l))

end FTQCLean.SignedExpansion

end

/-!
## The scalar threshold calculation in published Definition 24

The positive fixed point in Eq. (8.5) has exponent `-1/k`, not
`-k` as printed in Eq. (8.6). This is separate from verifying the
operator-product premise in the source's Lemma 12.
-/

namespace FTQCLean.AharonovBenOr

theorem generalNoise_rate_decreases_iff {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {k : Nat} (hk : k ≠ 0) :
    c * (2 * η) ^ (k + 1) < 2 * η ↔ η < c ^ (-(1 : ℝ) / k) / 2 := by
  have hη' : 0 < 2 * η := by positivity
  calc
    _ ↔ c * (2 * η) ^ k < 1 := by
      rw [pow_succ, ← mul_assoc]
      have h : (c * (2 * η) ^ k) * (2 * η) < 1 * (2 * η) ↔
          c * (2 * η) ^ k < 1 := mul_lt_mul_iff_left₀ hη'
      simpa only [one_mul] using h
    _ ↔ 2 * η < c ^ (-(1 : ℝ) / k) := mul_pow_lt_one_iff_lt_rpow hc hη'.le hk
    _ ↔ _ := by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm η]

/-- At `k > 1` the printed expression is strictly smaller than the
fixed point when the coefficient exceeds one. It can be a conservative
choice, but is not the stated solution of the fixed-point equation. -/
theorem printed_generalNoise_rate_lt_corrected {c : ℝ} (hc : 1 < c)
    {k : Nat} (hk : 1 < k) :
    c ^ (-(k : ℝ)) / 2 < c ^ (-(1 : ℝ) / k) / 2 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.rpow_lt_rpow_of_exponent_lt hc
  rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ (zero_lt_one.trans hk')]
  nlinarith

end FTQCLean.AharonovBenOr
