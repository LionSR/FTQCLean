/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# Dimension divisible by a power of two from anticommuting pairs

Split an invariant space into the two eigenspaces of an involution. A second,
anticommuting involution exchanges the two summands. Iterating needs only that
the remaining operators preserve the first summand. In particular the `X`
operators need not commute with one another.

Compare the one-pair determinant argument for invertible operators in
`QICLean.Spectral.Eigenvalue.AnticommutingEvenDimension`.
-/

namespace Module.End

variable {K E : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

private theorem finrank_eq_two_mul_of_exchange (U : Submodule K E) (X Z : End K E)
    (hx : X * X = 1) (hz : Z * Z = 1) (ha : X * Z = -(Z * X))
    (hX : ∀ v ∈ U, X v ∈ U) (hZ : ∀ v ∈ U, Z v ∈ U) :
    finrank K U = 2 * finrank K (U ⊓ Z.eigenspace 1 : Submodule K E) := by
  let P := U ⊓ Z.eigenspace 1
  let N := U ⊓ Z.eigenspace (-1)
  have xx (v : E) : X (X v) = v := DFunLike.congr_fun hx v
  have zz (v : E) : Z (Z v) = v := DFunLike.congr_fun hz v
  have zx (v : E) : Z (X v) = -X (Z v) := by
    have h : X (Z v) = -Z (X v) := DFunLike.congr_fun ha v
    rw [h, neg_neg]
  have hp (v : E) : v ∈ P ↔ v ∈ U ∧ Z v = v := by simp [P]
  have hn (v : E) : v ∈ N ↔ v ∈ U ∧ Z v = -v := by simp [N]
  have hswap : P ≃ₗ[K] N :=
    { toFun := fun v => ⟨X v, (hn _).2 ⟨hX _ v.property.1, by rw [zx, ((hp _).1 v.property).2]⟩⟩
      invFun := fun v => ⟨X v, (hp _).2 ⟨hX _ v.property.1, by
        rw [zx, ((hn _).1 v.property).2, map_neg, neg_neg]⟩⟩
      left_inv := fun v => Subtype.ext (xx v)
      right_inv := fun v => Subtype.ext (xx v)
      map_add' := fun _ _ => Subtype.ext (map_add X _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul X _ _) }
  have hsum : P ⊔ N = U := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun v hv => ?_
    apply ((P ⊔ N : Submodule K E).smul_mem_iff (NeZero.ne (2 : K))).1
    have hvp : v + Z v ∈ P := (hp _).2 ⟨U.add_mem hv (hZ _ hv), by rw [map_add, zz, add_comm]⟩
    have hvn : v - Z v ∈ N := (hn _).2 ⟨U.sub_mem hv (hZ _ hv), by rw [map_sub, zz, neg_sub]⟩
    rw [two_smul, show v + v = (v + Z v) + (v - Z v) by abel]
    exact Submodule.add_mem_sup hvp hvn
  have hinf : P ⊓ N = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    have h : v = -v := ((hp _).1 hv.1).2.symm.trans ((hn _).1 hv.2).2
    rw [Submodule.mem_bot]
    have hzero : (2 : K) • v = 0 := by rwa [two_smul, ← eq_neg_iff_add_eq_zero]
    exact (smul_eq_zero.mp hzero).resolve_left (NeZero.ne _)
  have h := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [hsum, hinf, finrank_bot, add_zero, ← hswap.finrank_eq, ← two_mul] at h
  exact h

/-- Each anticommuting pair doubles the dimension of a common invariant subspace,
provided that later operators commute with earlier splitting involutions. -/
theorem two_pow_dvd_finrank_of_pauliPairs {n : ℕ} (X Z : Fin n → End K E)
    (hx : ∀ i, X i * X i = 1) (hz : ∀ i, Z i * Z i = 1)
    (ha : ∀ i, X i * Z i = -(Z i * X i))
    (hcx : ∀ i j, i < j → Z i * X j = X j * Z i)
    (hcz : ∀ i j, i < j → Z i * Z j = Z j * Z i)
    (U : Submodule K E)
    (hX : ∀ i, ∀ v ∈ U, X i v ∈ U) (hZ : ∀ i, ∀ v ∈ U, Z i v ∈ U) :
    2 ^ n ∣ finrank K U := by
  induction n generalizing U with
  | zero => simp
  | succ n ih =>
    have hsplit := finrank_eq_two_mul_of_exchange U (X 0) (Z 0) (hx 0) (hz 0) (ha 0) (hX 0) (hZ 0)
    rw [hsplit, pow_succ']
    apply Nat.mul_dvd_mul_left
    refine ih (fun i => X i.succ) (fun i => Z i.succ) (fun i => hx _)
      (fun i => hz _) (fun i => ha _) (fun i j h => hcx _ _ (Fin.succ_lt_succ_iff.2 h))
      (fun i j h => hcz _ _ (Fin.succ_lt_succ_iff.2 h)) _ ?_ ?_
    · intro i v hv
      exact ⟨hX _ _ hv.1, mapsTo_genEigenspace_of_comm
        (show Commute (Z 0) (X i.succ) from hcx _ _ (Fin.succ_pos i)) 1 1 hv.2⟩
    · intro i v hv
      exact ⟨hZ _ _ hv.1, mapsTo_genEigenspace_of_comm
        (show Commute (Z 0) (Z i.succ) from hcz _ _ (Fin.succ_pos i)) 1 1 hv.2⟩

end Module.End
