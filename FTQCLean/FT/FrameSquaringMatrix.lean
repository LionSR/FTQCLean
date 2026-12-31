/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FrameSquaring
import FTQCLean.FT.PairPhases
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Frame squaring for system ⊗ bath matrices

The concrete part of `FrameSquaring`.
* The system is `ι → F2` (computational basis of qubits `ι`) and the bath is `B`.
* `pauli x z` is the Pauli string `X^x Z^z` on the system, the identity on the bath.
* `lift K` is `1 ⊗ K` for a bath operator `K`.

Results:
* `pauli_mul_lift_sum_coef`: **the Pauli expansion** `U = ∑_{x,z} pauli x z * lift (coef U x z)`.
* `sysPaulis`: the site Paulis `X_a, Z_a, Y_a` as an instance of `Paulis`.
* `D_pauli_mul_lift`: the projector `D a` of `FrameSquaring` keeps a Pauli component exactly when
  it is non-identity at `a`.
* `sum_coef_sq`: Parseval, `∑_{x,z} ‖coef M x z ψ‖² = 2⁻ⁿ ∑_s ‖M (|s⟩ ⊗ ψ)‖²`.
  `sum_coef_sq_eq_one`: for unitary `U` these numbers sum to `1`.
* `twirled_errorProb_le`: **the main theorem.** If the fault paths of `U` are locally bounded with
  rate `ε`, the twirled probability that the Pauli error is non-identity on all of `S` is at most
  `((3/2) ε) ^ (2 #S)`.

The twirl identity is in `FrameSquaringTwirl`. Not proved here: the version with several noise
periods, which is on paper only (`docs/research/frame_squaring.md`, "Many periods").
-/

open Finset Matrix PairPhases
open scoped Matrix.Norms.L2Operator

namespace FrameSquaring

variable {ι : Type} [Fintype ι]

/-- The phase `(-1)^{z · s}`. -/
noncomputable def ph (z s : ι → F2) : ℂ := (F2.sign ℝ (z ⬝ᵥ s) : ℂ)

theorem ph_add (z s t : ι → F2) : ph z (s + t) = ph z s * ph z t := by
  simp [ph, dotProduct_add, F2.sign_add]

theorem ph_add_left (z z' s : ι → F2) : ph (z + z') s = ph z s * ph z' s := by
  simp [ph, add_dotProduct, F2.sign_add]

theorem ph_mul_self (z s : ι → F2) : ph z s * ph z s = 1 := by
  unfold ph; rw [← Complex.ofReal_mul, F2.sign_mul_self]; simp

theorem star_ph (z s : ι → F2) : star (ph z s) = ph z s := by
  simp [ph, Complex.conj_ofReal]

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- In characteristic `2`, `a = b + c` iff `c = a + b`. -/
theorem eq_add_iff (a b c : ι → F2) : a = b + c ↔ c = a + b := by
  have h : ∀ x y w : F2, x = y + w ↔ w = x + y := by decide
  constructor
  · intro hh; funext i; exact (h _ _ _).1 (congrFun hh i)
  · intro hh; funext i; exact (h _ _ _).2 (congrFun hh i)

/-- `∑_z (-1)^{z · s} = 2^n [s = 0]`. -/
theorem sum_ph (s : ι → F2) :
    ∑ z, ph z s = if s = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ z, ph z s = ∏ a, (F2.sign ℝ (z a * s a) : ℂ) := fun z => by
    unfold ph dotProduct
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp [F2.sign_eq_ite]
    | insert a T ha ih => rw [sum_insert ha, prod_insert ha, F2.sign_add]; push_cast; rw [ih]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun a (t : F2) => (F2.sign ℝ (t * s a) : ℂ))]
  have h2 : ∀ a, ∑ t : F2, (F2.sign ℝ (t * s a) : ℂ) = if s a = 0 then 2 else 0 := fun a => by
    rw [show (univ : Finset F2) = {0, 1} from by decide, sum_pair (by decide)]
    rcases F2.eq_zero_or_eq_one (s a) with h | h <;> norm_num [h, F2.sign_eq_ite]
  simp_rw [h2]
  split_ifs with hs
  · subst hs; simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hs
    exact prod_eq_zero (mem_univ a)
      (by rw [ite_eq_right_iff.2 fun h => absurd h (by simpa using ha)])

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The Pauli string `X^x Z^z` on the system: `|s, b⟩ ↦ (-1)^{z·s} |s + x, b⟩`. -/
noncomputable def pauli (x z : ι → F2) : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ :=
  fun p q => if p.2 = q.2 ∧ p.1 = q.1 + x then ph z q.1 else 0

/-- `1 ⊗ K`. -/
def lift (K : Matrix B B ℂ) : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ :=
  fun p q => if p.1 = q.1 then K p.2 q.2 else 0

/-- The bath coefficient of the Pauli string `X^x Z^z` in `U`. -/
noncomputable def coef (U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) (x z : ι → F2) :
    Matrix B B ℂ :=
  fun b b' => ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ s, ph z s * U (s + x, b) (s, b')

theorem pauli_mul_lift_apply (x z : ι → F2) (K : Matrix B B ℂ) (p q : (ι → F2) × B) :
    (pauli x z * lift K : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) p q =
      if p.1 = q.1 + x then ph z q.1 * K p.2 q.2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [pauli, lift]
  rw [sum_eq_single q.1 (fun s _ hs => sum_eq_zero fun b _ => by simp [hs])
    (by simp)]
  rw [sum_eq_single p.2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  split_ifs <;> simp_all

/-- Products of Pauli components: `(P K) (P' K') = (-1)^{z·x'} (P P'') (K K')`. -/
theorem pauli_mul_lift_mul (x z x' z' : ι → F2) (K K' : Matrix B B ℂ) :
    (pauli x z * lift K * (pauli x' z' * lift K') :
      Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) =
      ph z x' • (pauli (x + x') (z + z') * lift (K * K')) := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, pauli_mul_lift_apply]
  simp only [pauli_mul_lift_apply]
  rw [sum_eq_single (q.1 + x') (fun s _ hs => sum_eq_zero fun b _ => by simp [hs]) (by simp)]
  simp only [ite_true]
  have hc : p.1 = q.1 + x' + x ↔ p.1 = q.1 + (x + x') := by rw [add_assoc, add_comm x' x]
  by_cases h : p.1 = q.1 + (x + x')
  · simp only [eq_true (hc.2 h), eq_true h, ite_true, Matrix.mul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [ph_add, ph_add_left]; ring
  · simp [eq_false (mt hc.1 h), eq_false h]

theorem star_pauli_mul_lift (x z : ι → F2) (K : Matrix B B ℂ) :
    star (pauli x z * lift K : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) =
      ph z x • (pauli x z * lift Kᴴ) := by
  ext p q
  rw [star_eq_conjTranspose, conjTranspose_apply, Matrix.smul_apply, pauli_mul_lift_apply,
    pauli_mul_lift_apply]
  have hc : q.1 = p.1 + x ↔ p.1 = q.1 + x := by
    rw [eq_add_iff, eq_add_iff p.1, add_comm q.1]
  by_cases h : p.1 = q.1 + x
  · simp only [eq_true (hc.2 h), eq_true h, ite_true]
    rw [h, ph_add, star_mul', star_mul', star_ph, star_ph, conjTranspose_apply, smul_eq_mul]
    ring
  · simp [eq_false (mt hc.1 h), eq_false h]

theorem pauli_zero_mul_lift_one :
    (pauli 0 0 * lift 1 : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) = 1 := by
  ext p q
  rw [pauli_mul_lift_apply, add_zero]
  simp only [Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all [ph, F2.sign_eq_ite]

theorem pauli_mul_lift_one_mem_unitary (x z : ι → F2) :
    (pauli x z * lift 1 : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) ∈ unitary _ := by
  have h : ph z x • ph z x • (pauli (x + x) (z + z) * lift (1 : Matrix B B ℂ) :
      Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) = 1 := by
    rw [smul_smul, ph_mul_self, one_smul, F2.vec_add_self, F2.vec_add_self,
      pauli_zero_mul_lift_one]
  rw [Unitary.mem_iff, star_pauli_mul_lift, conjTranspose_one, smul_mul_assoc, mul_smul_comm,
    pauli_mul_lift_mul, mul_one]
  exact ⟨h, h⟩

/-- Conjugating a Pauli component by a Pauli string multiplies it by the commutation sign. -/
theorem conj_pauli_mul_lift (x z x' z' : ι → F2) (K : Matrix B B ℂ) :
    (pauli x z * lift 1 * (pauli x' z' * lift K) * star (pauli x z * lift 1) :
      Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) =
      (ph z x' * ph z' x) • (pauli x' z' * lift K) := by
  rw [star_pauli_mul_lift, conjTranspose_one, mul_smul_comm, pauli_mul_lift_mul, smul_mul_assoc,
    pauli_mul_lift_mul, smul_smul, one_mul, mul_one]
  have h1 : x + x' + x = x' := by rw [add_comm x x', add_assoc, F2.vec_add_self, add_zero]
  have h2 : z + z' + z = z' := by rw [add_comm z z', add_assoc, F2.vec_add_self, add_zero]
  rw [h1, h2, ph_add_left, smul_smul]
  congr 1
  linear_combination (ph z x' * ph z' x) * ph_mul_self z x

omit [DecidableEq ι] in
theorem ph_zero (y : ι → F2) : ph 0 y = 1 := by simp [ph, F2.sign_eq_ite]

omit [DecidableEq ι] in
theorem ph_zero' (y : ι → F2) : ph y 0 = 1 := by simp [ph, F2.sign_eq_ite]

theorem ph_single (a : ι) (y : ι → F2) : ph (Pi.single a 1) y = F2.sign ℝ (y a) := by
  simp [ph, single_dotProduct]

theorem ph_single' (a : ι) (y : ι → F2) : ph y (Pi.single a 1) = F2.sign ℝ (y a) := by
  simp [ph, dotProduct_single]

/-- The `X` part of the site Paulis `X_a, Z_a, Y_a`. -/
def siteX (a : ι) : Fin 3 → ι → F2 := ![Pi.single a 1, 0, Pi.single a 1]

/-- The `Z` part of the site Paulis `X_a, Z_a, Y_a`. -/
def siteZ (a : ι) : Fin 3 → ι → F2 := ![0, Pi.single a 1, Pi.single a 1]

theorem ph_site {a b : ι} (hab : a ≠ b) (i j : Fin 3) : ph (siteZ a i) (siteX b j) = 1 := by
  fin_cases i <;> fin_cases j <;> simp [siteX, siteZ, ph_zero, ph_single, F2.sign_eq_ite,
    Ne.symm hab]

/-- The site Paulis of the system, up to phase (`Y_a` is `X_a Z_a`). -/
noncomputable def sysPaulis : Paulis (Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) ι where
  u a i := ⟨pauli (siteX a i) (siteZ a i) * lift 1, pauli_mul_lift_one_mem_unitary _ _⟩
  comm a b hab i j := by
    rw [pauli_mul_lift_mul, pauli_mul_lift_mul, ph_site hab, ph_site (Ne.symm hab), add_comm,
      add_comm (siteZ a i)]

theorem sysPaulis_u (a : ι) (i : Fin 3) :
    (((sysPaulis (B := B)).u a i : unitary _) : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) =
      pauli (siteX a i) (siteZ a i) * lift 1 := rfl

/-- **`D a` keeps a Pauli component exactly when it is non-identity at `a`.** -/
theorem D_pauli_mul_lift (a : ι) (x z : ι → F2) (K : Matrix B B ℂ) :
    (sysPaulis (B := B)).D a (pauli x z * lift K) =
      if x a = 0 ∧ z a = 0 then 0 else pauli x z * lift K := by
  rw [Paulis.D_apply]
  simp only [sysPaulis_u, conj_pauli_mul_lift, ← sum_smul, smul_smul, ← sub_smul]
  simp only [Fin.sum_univ_three, siteX, siteZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ph_zero, ph_zero', ph_single,
    ph_single']
  rcases F2.eq_zero_or_eq_one (x a) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (z a) with hz | hz <;> norm_num [hx, hz, F2.sign_eq_ite]

/-- **The Pauli expansion.** -/
theorem pauli_mul_lift_sum_coef (U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) :
    ∑ x, ∑ z, (pauli x z * lift (coef U x z) : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) = U := by
  ext p q
  simp only [Matrix.sum_apply, pauli_mul_lift_apply]
  rw [sum_eq_single (p.1 + q.1) (fun x _ hx => sum_eq_zero fun z _ => by
    rw [ite_eq_right_iff]; intro h; exact absurd ((eq_add_iff _ _ _).1 h) hx) (by simp)]
  have hpq : p.1 = q.1 + (p.1 + q.1) := (eq_add_iff _ _ _).2 rfl
  have h2 : ∀ c d : F2, c + d = 0 ↔ c = d := by decide
  simp only [eq_true hpq, ite_true, coef]
  calc ∑ z, ph z q.1 * (((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ s, ph z s * U (s + (p.1 + q.1), p.2) (s, q.2))
      = ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ s, U (s + (p.1 + q.1), p.2) (s, q.2) *
          ∑ z, ph z (q.1 + s) := by
        rw [mul_sum]; simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun z _ => ?_
        rw [ph_add]; ring
    _ = U p q := by
        simp_rw [sum_ph]
        rw [sum_eq_single q.1 (fun s _ hs => by
          have : ¬ q.1 + s = 0 := fun h => hs (funext fun a => ((h2 _ _).1 (congrFun h a)).symm)
          simp [this]) (by simp)]
        have h0 : q.1 + q.1 = 0 := by funext a; exact (h2 _ _).2 rfl
        have h3 : q.1 + (p.1 + q.1) = p.1 := by
          have : ∀ c d : F2, d + (c + d) = c := by decide
          funext a; exact this _ _
        simp only [h0, ite_true, h3]
        field_simp

/-- `piS l` keeps a Pauli component exactly when it is non-identity on all of `l`. -/
theorem piS_pauli_mul_lift (l : List ι) (x z : ι → F2) (K : Matrix B B ℂ) :
    (sysPaulis (B := B)).piS l (pauli x z * lift K) =
      if ∀ a ∈ l, ¬ (x a = 0 ∧ z a = 0) then pauli x z * lift K else 0 := by
  induction l with
  | nil => simp [Paulis.piS]
  | cons a l ih =>
    simp only [Paulis.piS, LinearMap.comp_apply, ih, List.forall_mem_cons]
    split_ifs with h1 h2 h2 <;> simp_all [D_pauli_mul_lift]

omit [Fintype B] [DecidableEq B] in
theorem coef_zero (x z : ι → F2) :
    coef (0 : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) x z = 0 := by
  ext b b'; simp [coef]

omit [Fintype B] [DecidableEq B] in
theorem coef_sum {α : Type*} (s : Finset α) (f : α → Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ)
    (x z : ι → F2) : coef (∑ i ∈ s, f i) x z = ∑ i ∈ s, coef (f i) x z := by
  ext b b'
  simp only [coef, Matrix.sum_apply, mul_sum]
  rw [sum_comm]

theorem coef_pauli_mul_lift (x' z' : ι → F2) (K : Matrix B B ℂ) (x z : ι → F2) :
    coef (pauli x' z' * lift K) x z = if x' = x ∧ z' = z then K else 0 := by
  ext b b'
  simp only [coef, pauli_mul_lift_apply, add_left_cancel_iff]
  by_cases hx : x = x'
  · have hs : ∀ s : ι → F2, ph z s * ph z' s = ph (z' + z) s := fun s => by
      rw [ph_add_left, mul_comm]
    have h2 : ∀ c d : F2, c + d = 0 ↔ c = d := by decide
    have hz : z' + z = 0 ↔ z' = z :=
      ⟨fun h => funext fun a => (h2 _ _).1 (congrFun h a), fun h => h ▸ F2.vec_add_self _⟩
    simp only [hx, ite_true, ← mul_assoc, hs, ← sum_mul]
    have hsum : ∑ s, ph (z' + z) s = ∑ s, ph s (z' + z) :=
      sum_congr rfl fun s _ => by simp only [ph, dotProduct_comm]
    rw [hsum, sum_ph]
    by_cases h : z' = z
    · simp [h, F2.vec_add_self]
    · simp [h, mt hz.1 h]
  · simp [hx, Ne.symm hx]

theorem coef_piS (S : Finset ι) (U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) (x z : ι → F2) :
    coef ((sysPaulis (B := B)).piS S.toList U) x z =
      if ∀ a ∈ S, ¬ (x a = 0 ∧ z a = 0) then coef U x z else 0 := by
  conv_lhs => rw [← pauli_mul_lift_sum_coef U]
  simp only [map_sum, piS_pauli_mul_lift, mem_toList, coef_sum]
  rw [sum_eq_single x (fun x' _ hx => sum_eq_zero fun z' _ => by
    split_ifs <;> simp_all [coef_pauli_mul_lift, coef_zero]) (by simp)]
  rw [sum_eq_single z (fun z' _ hz => by
    split_ifs <;> simp_all [coef_pauli_mul_lift, coef_zero]) (by simp)]
  split_ifs <;> simp_all [coef_pauli_mul_lift, coef_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
/-- `‖A v‖² ≤ ‖A‖² ‖v‖²` for the operator norm, written with sums of squares. -/
theorem sum_norm_mulVec_sq_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (v : n → ℂ) : ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa using h

/-- Parseval for the characters: `∑_z |2⁻ⁿ ∑_s (-1)^{z·s} w s|² = 2⁻ⁿ ∑_s |w s|²`. -/
theorem sum_norm_ph_sq (w : (ι → F2) → ℂ) :
    ∑ z : ι → F2, ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ s, ph z s * w s‖ ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s, ‖w s‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_mul, map_sum, map_mul]
  have hc : ∀ z s : ι → F2, (starRingEnd ℂ) (ph z s) = ph z s := star_ph
  have hN : (starRingEnd ℂ) ((2 : ℂ) ^ Fintype.card ι)⁻¹ = ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by
    rw [map_inv₀, map_pow, map_ofNat]
  have h2 : ∀ c d : F2, c + d = 0 ↔ c = d := by decide
  simp_rw [hc, hN]
  set N := (2 : ℂ) ^ Fintype.card ι
  have hN0 : N ≠ 0 := pow_ne_zero _ two_ne_zero
  calc _ = ∑ s, ∑ t, N⁻¹ * N⁻¹ * (w t * (starRingEnd ℂ) (w s)) * ∑ z, ph z (s + t) := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
        rw [ph_add]; ring
    _ = _ := by
        simp_rw [sum_ph, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_eq_single s (fun t _ ht => by
          have : ¬ s + t = 0 := fun h => ht (funext fun a => ((h2 _ _).1 (congrFun h a)).symm)
          simp [this]) (by simp)]
        simp only [F2.vec_add_self, ite_true]
        field_simp
        ring

/-- The system⊗bath vector `|s⟩ ⊗ ψ`. -/
def vec (s : ι → F2) (ψ : B → ℂ) : (ι → F2) × B → ℂ := fun p => if p.1 = s then ψ p.2 else 0

omit [DecidableEq B] in
theorem coef_mulVec (M : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) (x z : ι → F2) (ψ : B → ℂ)
    (b : B) : (coef M x z *ᵥ ψ) b =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ s, ph z s * (M *ᵥ vec s ψ) (s + x, b) := by
  have h : ∀ s, (M *ᵥ vec s ψ) (s + x, b) = ∑ b', M (s + x, b) (s, b') * ψ b' := fun s => by
    simp only [mulVec, dotProduct, vec, Fintype.sum_prod_type]
    rw [sum_eq_single s (fun t _ ht => sum_eq_zero fun b' _ => by simp [ht]) (by simp)]
    simp
  simp_rw [h]
  simp only [mulVec, dotProduct, coef, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b' _ => by ring

omit [DecidableEq B] in
/-- **Parseval for the Pauli coefficients.** `∑_{x,z} ‖coef M x z ψ‖² = 2⁻ⁿ ∑_s ‖M (|s⟩ ⊗ ψ)‖²`. -/
theorem sum_coef_sq (M : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) (ψ : B → ℂ) :
    ∑ x, ∑ z, ∑ b, ‖(coef M x z *ᵥ ψ) b‖ ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s, ∑ p, ‖(M *ᵥ vec s ψ) p‖ ^ 2 := by
  simp_rw [coef_mulVec]
  have h1 : ∀ x, ∑ z, ∑ b, ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ s, ph z s * (M *ᵥ vec s ψ) (s + x, b)‖ ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s, ∑ b, ‖(M *ᵥ vec s ψ) (s + x, b)‖ ^ 2 := fun x => by
    conv_rhs => rw [sum_comm, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_norm_ph_sq _
  rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  exact Equiv.sum_comp (Equiv.addLeft s) (fun t => ∑ b, ‖(M *ᵥ vec s ψ) (t, b)‖ ^ 2)

/-- `∑_{x,z} ‖coef M x z ψ‖² ≤ ‖M‖²` for a unit vector `ψ`. -/
theorem sum_coef_sq_le (M : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) {ψ : B → ℂ}
    (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1) : ∑ x, ∑ z, ∑ b, ‖(coef M x z *ᵥ ψ) b‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hv : ∀ s : ι → F2, ∑ p, ‖vec s ψ p‖ ^ 2 = 1 := fun s => by
    rw [Fintype.sum_prod_type, sum_eq_single s (fun t _ ht => by simp [vec, ht]) (by simp)]
    simpa [vec] using hψ
  rw [sum_coef_sq]
  calc _ ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s : ι → F2, ‖M‖ ^ 2 := by
        gcongr with s
        simpa [hv s] using sum_norm_mulVec_sq_le M (vec s ψ)
    _ = ‖M‖ ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
        push_cast
        field_simp

/-- **Random Pauli frames square the noise rate.** Let the system⊗bath unitary of one noise
period be `U = ∑_Ω W Ω`, where the fault-path operator `W Ω` commutes with `X_a, Z_a, Y_a` at every
qubit `a ∉ Ω`, and let the `W Ω` be locally bounded with rate `ε`. Let the bath start in the unit
vector `ψ`. Twirled by uniformly random Pauli frames, the period applies the Pauli error `X^x Z^z`
with probability `∑_b ‖(coef U x z ψ) b‖²` (`ptr_twirl_eq` in `FrameSquaringTwirl`). The
probability that the error is non-identity on every qubit of `S` is at most `((3/2) ε) ^ (2 #S)`.
-/
theorem twirled_errorProb_le (U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ)
    (W : Finset ι → Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) (hU : ∑ Ω, W Ω = U)
    (hW : ∀ Ω a, a ∉ Ω → (sysPaulis (B := B)).CommAt a (W Ω)) {ε : ℝ}
    (hloc : IsLocallyBounded W fun _ => ε) {ψ : B → ℂ} (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1)
    (S : Finset ι) :
    ∑ x, ∑ z, (if ∀ a ∈ S, ¬ (x a = 0 ∧ z a = 0) then ∑ b, ‖(coef U x z *ᵥ ψ) b‖ ^ 2 else 0) ≤
      ((3 / 2) * ε) ^ (2 * #S) := by
  have h1 : ∀ x z : ι → F2, (if ∀ a ∈ S, ¬ (x a = 0 ∧ z a = 0) then
      ∑ b, ‖(coef U x z *ᵥ ψ) b‖ ^ 2 else 0) =
      ∑ b, ‖(coef ((sysPaulis (B := B)).piS S.toList U) x z *ᵥ ψ) b‖ ^ 2 := fun x z => by
    rw [coef_piS]
    split_ifs <;> simp
  simp_rw [h1]
  refine (sum_coef_sq_le _ hψ).trans ?_
  have h2 := sysPaulis.norm_piS_sum_le W hW hloc S
  rw [hU] at h2
  rw [pow_mul']
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

omit [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] in
theorem sum_norm_sq_eq_dotProduct {n : Type} [Fintype n] (w : n → ℂ) :
    ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  simp [dotProduct, Complex.conj_mul']

/-- For a unitary `U`, `∑_{x,z} ‖coef U x z ψ‖² = ‖ψ‖²`. -/
theorem sum_coef_sq_eq {U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ} (hU : U ∈ unitary _)
    (ψ : B → ℂ) : ∑ x, ∑ z, ∑ b, ‖(coef U x z *ᵥ ψ) b‖ ^ 2 = ∑ b, ‖ψ b‖ ^ 2 := by
  have hv : ∀ s : ι → F2, ∑ p, ‖(U *ᵥ vec s ψ) p‖ ^ 2 = ∑ b, ‖ψ b‖ ^ 2 := fun s => by
    have h : ∑ p, ‖(U *ᵥ vec s ψ) p‖ ^ 2 = ∑ p, ‖vec s ψ p‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [sum_norm_sq_eq_dotProduct, sum_norm_sq_eq_dotProduct, star_mulVec, ← dotProduct_mulVec,
        mulVec_mulVec, ← star_eq_conjTranspose, (Unitary.mem_iff.1 hU).1, one_mulVec]
    rw [h, Fintype.sum_prod_type, sum_eq_single s (fun t _ ht => by simp [vec, ht]) (by simp)]
    simp [vec]
  rw [sum_coef_sq]
  simp only [hv, sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

/-- For a unitary `U` and a unit vector `ψ` the probabilities `∑_b ‖(coef U x z ψ) b‖²` sum to `1`.
-/
theorem sum_coef_sq_eq_one {U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ} (hU : U ∈ unitary _)
    {ψ : B → ℂ} (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1) : ∑ x, ∑ z, ∑ b, ‖(coef U x z *ᵥ ψ) b‖ ^ 2 = 1 := by
  rw [sum_coef_sq_eq hU, hψ]

end FrameSquaring
