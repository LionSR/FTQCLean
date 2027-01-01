/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Trials

/-!
# Arbitrary side information disclosed after commitment

After emitting an answer, give the strategy the true past input
and any finite random variable. The answer marginal must be the
one produced by a legal prefix decision. The auxiliary information
may include even the physical fault tape and the split outcomes.
The next independent experiment starts only after this disclosure.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Trial

variable {w k : ℕ} {R : F2 → Reports m T → ℝ}

structure Extension (R : F2 → Reports m T → ℝ) (w : ℕ) (X : Type) [Fintype X] where
  decision : Decision m T w
  joint : F2 → F2 → X → ℝ
  nonneg : ∀ b y x, 0 ≤ joint b y x
  forget : ∀ b y, ∑ x, joint b y x = answer R decision b y

inductive Tree (R : F2 → Reports m T → ℝ) (w : ℕ) : ℕ → Type 1
  | done : Tree R w 0
  | step {k : ℕ} {X : Type} [Fintype X] (E : Extension R w X)
      (next : F2 → F2 → X → Tree R w k) : Tree R w (k + 1)

noncomputable def play : {k : ℕ} → Tree R w k → Bits k → Bits k → ℝ
  | _, .done, _, _ => 1
  | _, @Tree.step _ _ _ _ _ X i E next, b, y =>
      letI : Fintype X := i
      ∑ x : X, E.joint (b 0) (y 0) x * play (next (b 0) (y 0) x) (Fin.tail b) (Fin.tail y)

theorem probability (hR : ∀ b, IsProbDist (R b)) (S : Tree R w k) (b : Bits k) :
    IsProbDist (play S b) := by
  induction S with
  | done =>
    constructor
    · exact fun _ => zero_le_one
    simp [play, Bits]
  | @step k X _ E next ih =>
    constructor
    · intro y
      rw [play]
      exact sum_nonneg fun x _ => mul_nonneg (E.nonneg _ _ x) ((ih _ _ x _).nonneg _)
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => F2).sum_comp, Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (total R hR E.decision (b 0))
    simp only [Fin.consEquiv_apply, play, Fin.cons_zero, Fin.tail_cons]
    rw [sum_comm]
    simp_rw [← mul_sum, fun x => (ih (b 0) a x (Fin.tail b)).sum_eq_one, mul_one]
    exact E.forget _ _

theorem score {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, answer R D b b ≤ 2 * c)
    (S : Tree R w k) :
    ∑ b, play S b b ≤ (2 * c) ^ k := by
  induction S with
  | done => simp [Bits, play]
  | @step k X _ E next ih =>
    rw [pow_succ', ← (Fin.consEquiv fun _ : Fin (k + 1) => F2).sum_comp, Fintype.sum_prod_type]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (upper E.decision)
      (pow_nonneg (mul_nonneg (by norm_num) hc) k))
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    simp only [Fin.consEquiv_apply, play, Fin.cons_zero, Fin.tail_cons]
    rw [sum_comm, ← E.forget, sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih a a x) (E.nonneg _ _ _)

theorem hard_input {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, answer R D b b ≤ 2 * c)
    (S : Tree R w k) :
    ∃ b, play S b b ≤ c ^ k := by
  by_contra! h
  have h' : ∑ _ : Bits k, c ^ k < ∑ b, play S b b :=
    sum_lt_sum_of_nonempty univ_nonempty fun b _ => h b
  have eq : ∑ _ : Bits k, c ^ k = (2 * c) ^ k := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
    simp only [Bits, Fintype.card_fun, Fintype.card_fin, show Fintype.card F2 = 2 from rfl,
      Nat.cast_pow, Nat.cast_ofNat]
  exact (not_lt_of_ge (score hc upper S)) (eq ▸ h')

end Trial

end LatticeSurgery.Seam.Parallel.Merged.Deadline
