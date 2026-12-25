/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.QuotientRing

/-!
# Transfer along a cycle and the solutions of `X r = Y r = Z r` on a torus

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.6, L623) state, after Bravyi–Leemhuis–Terhal
(arXiv:1006.4871), that the Chamon code on the `2L₁ × 2L₂ × 2L₃` torus encodes
`4 gcd(L₁, L₂, L₃)` qubits. By `XYZProduct.numLogical_chamon_eq_finrank_relations` this number
is the dimension of the relations among the generators. A relation is a function `r` on the odd
sites with `X r = Y r = Z r` at every even site, where `X`, `Y`, `Z` add the values at the two
neighbours in the directions `1`, `2`, `3`. This file computes the dimension of the space of
solutions of `X r = Y r = Z r` on the whole torus `ℤ_{2L₁} × ℤ_{2L₂} × ℤ_{2L₃}` over `𝔽₂`:
it is `8 gcd(L₁, L₂, L₃)`.

## The argument: transfer along one axis

Over `𝔽₂` the condition `X r = ψ r` along a cycle `ℤ_{2L}`, for `r : ℤ_{2L} → M` and an
operator `ψ` on the values, is the recurrence `r (j + 1) + r (j - 1) = ψ (r j)`. Its solutions
on the line are determined by `r 0` and `r 1`, and for every solution
`D_n(ψ) (r j) = r (j + n) + r (j - n)`, where `D_n` is the Dickson polynomial of `𝔽₂`
(`D_0 = 0`, `D_1 = s`, `D_{n+2} = s D_{n+1} + D_n`, so that `D_n(x + x⁻¹) = xⁿ + x⁻ⁿ`;
`CycleTransfer.chebD_apply_of_recurrence`). On the cycle `ℤ_{2L}` this gives `D_L(ψ) (r j) = 0`,
and conversely every pair of initial values in `ker D_L(ψ)` propagates to a `2L`-periodic
solution. Hence (`CycleTransfer.finrank_perSol`): for a `ψ`-invariant subspace `W`, the
solutions with values in `W` form a space of dimension `2 dim (W ∩ ker D_L(ψ))`.

Applied three times (`CycleTransfer.finrank_torusSol`):

* solutions on the torus = solutions along axis `1` with values in the solutions of the
  `(2, 3)`-plane, so the dimension is `2 dim (K₂ ∩ ker D_{L₁}(Y))`;
* on the planar solutions `K₂`, `Y = Z` pointwise, so `K₂ ∩ ker D_{L₁}(Y)` is the space of
  planar solutions with values in `ker D_{L₁}(Z)`, of dimension
  `2 dim (ker D_{L₁}(Z) ∩ ker D_{L₂}(Z))`;
* on `ℤ_{2L₃}`, `D_a(Z) f (j) = f (j + a) + f (j - a)`, so the kernel is the space of functions
  of period `2a`, and the two kernels meet in the functions of period `2 gcd(L₁, L₂, L₃)`, a
  space of that dimension (`CycleTransfer.finrank_perFun`).

This is the "propagation along the diagonal" of Bravyi–Leemhuis–Terhal, organised as a transfer
argument, with the gcd appearing through Bézout's identity. It works in characteristic `2`
without any semisimplicity (the lengths `2L_i` are even).

## Main definitions

* `CycleTransfer.chebD`: the Dickson polynomial `D_n` of `𝔽₂` evaluated at an operator.
* `CycleTransfer.perSol`: the solutions on `ℤ_n` of `r (j + 1) + r (j - 1) = ψ (r j)` with
  values in `W`.
* `CycleTransfer.shiftSum`: the operator `f ↦ (j ↦ f (j + e) + f (j - e))`.
* `CycleTransfer.perFun`: the functions on `ℤ_n` with period `p`.
* `CycleTransfer.torusSol`: the solutions of `X r = Y r = Z r` on the torus.

## Main statements

* `CycleTransfer.chebD_apply_of_recurrence`: `D_n(ψ) (u j) = u (j + n e) + u (j - n e)`.
* `CycleTransfer.finrank_perSol`: `dim = 2 dim (W ∩ ker D_L(ψ))` on `ℤ_{2L}`.
* `CycleTransfer.finrank_perFun`: functions on `ℤ_n` with period `d ∣ n` form a space of
  dimension `d`.
* `CycleTransfer.finrank_torusSol`: `dim = 8 gcd(L₁, L₂, L₃)`.
-/

open Module

namespace CycleTransfer

section Char2

variable {M : Type*} [AddCommGroup M] [Module F2 M]

/-- In a vector space over `𝔽₂` every vector is its own negative: `m + m = 0`. -/
theorem add_self_eq_zero (m : M) : m + m = 0 := by
  rw [← two_smul F2 m, show (2 : F2) = 0 by decide, zero_smul]

/-- Over `𝔽₂`, `a + b = 0` means `a = b`. -/
theorem eq_of_add_eq_zero {a b : M} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, add_self_eq_zero] using this

/-- Over `𝔽₂` a repeated summand cancels: `x + y + (z + (y + w)) = x + z + w`. -/
theorem add_cancel_mid (x y z w : M) : x + y + (z + (y + w)) = x + z + w := by
  calc x + y + (z + (y + w)) = x + z + w + (y + y) := by abel
    _ = _ := by rw [add_self_eq_zero, add_zero]

/-- Over `𝔽₂`, `a + b = c` means `a = c + b`. -/
theorem eq_add_of_add_eq {a b c : M} (h : a + b = c) : a = c + b := by
  rw [← h, add_assoc, add_self_eq_zero, add_zero]

/-- The **Dickson polynomial** `D_n` of `𝔽₂` (with parameter `1`) evaluated at an operator `ψ`:
`D_0 = 0`, `D_1 = ψ`, `D_{n+2} = ψ D_{n+1} + D_n`; it satisfies `D_n(x + x⁻¹) = xⁿ + x⁻ⁿ`
(Mathlib's `Polynomial.dickson 1 1` in characteristic `2`). It is the transfer polynomial of
the count of Bravyi–Leemhuis–Terhal (arXiv:1006.4871) for the Chamon code, used for the review
§4.6, L623. -/
def chebD (ψ : Module.End F2 M) : ℕ → Module.End F2 M
  | 0 => 0
  | 1 => ψ
  | n + 2 => ψ * chebD ψ (n + 1) + chebD ψ n

/-- `D_0 = 0` (review §4.6, L623). -/
@[simp] theorem chebD_zero (ψ : Module.End F2 M) : chebD ψ 0 = 0 := rfl

/-- `D_1(ψ) = ψ` (review §4.6, L623). -/
@[simp] theorem chebD_one (ψ : Module.End F2 M) : chebD ψ 1 = ψ := rfl

/-- The recurrence `D_{n+2} = ψ D_{n+1} + D_n` (review §4.6, L623). -/
theorem chebD_add_two (ψ : Module.End F2 M) (n : ℕ) :
    chebD ψ (n + 2) = ψ * chebD ψ (n + 1) + chebD ψ n := rfl

/-- `D_n(ψ)` commutes with `ψ` (a polynomial in `ψ`; review §4.6, L623, Chamon count). -/
theorem commute_chebD (ψ : Module.End F2 M) (n : ℕ) : Commute ψ (chebD ψ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact Commute.zero_right ψ
    | 1, _ => exact Commute.refl ψ
    | n + 2, ih =>
      rw [chebD_add_two]
      exact ((Commute.refl ψ).mul_right (ih (n + 1) (by omega))).add_right (ih n (by omega))

/-- **Dickson transfer along a recurrence** (Bravyi–Leemhuis–Terhal, arXiv:1006.4871, count of
the Chamon code; review §4.6, L623): if `u : G → M` satisfies `u (j + e) + u (j - e) = ψ (u j)`
for all `j`, then `D_n(ψ) (u j) = u (j + n • e) + u (j - n • e)`. -/
theorem chebD_apply_of_recurrence {G : Type*} [AddCommGroup G] (ψ : Module.End F2 M) (e : G)
    (u : G → M) (hu : ∀ j, u (j + e) + u (j - e) = ψ (u j)) (n : ℕ) (j : G) :
    chebD ψ n (u j) = u (j + n • e) + u (j - n • e) := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [add_self_eq_zero]
    | 1, _ => simpa using (hu j).symm
    | n + 2, ih =>
      rw [chebD_add_two, LinearMap.add_apply, mul_apply_eq_comp, ih (n + 1) (by omega),
        ih n (by omega), map_add]
      have h1 := hu (j + (n + 1) • e)
      have h2 := hu (j - (n + 1) • e)
      rw [show j + (n + 1) • e + e = j + (n + 2) • e by rw [add_assoc, ← succ_nsmul],
        show j + (n + 1) • e - e = j + n • e by rw [succ_nsmul]; abel] at h1
      rw [show j - (n + 1) • e + e = j - n • e by rw [succ_nsmul]; abel,
        show j - (n + 1) • e - e = j - (n + 2) • e by
          rw [show (n + 2) • e = (n + 1) • e + e from succ_nsmul e (n + 1)]; abel] at h2
      rw [← h1, ← h2]
      calc u (j + (n + 2) • e) + u (j + n • e) + (u (j - n • e) + u (j - (n + 2) • e)) +
            (u (j + n • e) + u (j - n • e))
          = u (j + (n + 2) • e) + u (j - (n + 2) • e) + (u (j + n • e) + u (j + n • e)) +
            (u (j - n • e) + u (j - n • e)) := by abel
        _ = _ := by rw [add_self_eq_zero, add_self_eq_zero, add_zero, add_zero]

end Char2

section ShiftSum

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M] [Module F2 M]

/-- The **shift sum** `f ↦ (j ↦ f (j + e) + f (j - e))` on functions on a group: the sum over
the two neighbours along `e`. On the torus it is the operator `X`, `Y` or `Z` of the generators
of the Chamon code (review §4.6, L617–623). -/
def shiftSum (e : G) : Module.End F2 (G → M) where
  toFun f j := f (j + e) + f (j - e)
  map_add' f g := by ext j; simp only [Pi.add_apply]; abel
  map_smul' c f := by ext j; simp [smul_add]

/-- The value of a shift sum (review §4.6, L617–623). -/
@[simp] theorem shiftSum_apply (e : G) (f : G → M) (j : G) :
    shiftSum e f j = f (j + e) + f (j - e) := rfl

/-- `D_n` of a shift sum: `D_n(S_e) f (j) = f (j + n • e) + f (j - n • e)` (review §4.6, L623;
Bravyi–Leemhuis–Terhal, arXiv:1006.4871). -/
theorem chebD_shiftSum_apply (e : G) (f : G → M) (n : ℕ) (j : G) :
    chebD (shiftSum e) n f j = f (j + n • e) + f (j - n • e) := by
  have hu : ∀ k : G, (fun j => f (j + (k + e))) + (fun j => f (j + (k - e))) =
      shiftSum e (fun j => f (j + k)) := fun k => by
    funext j
    simp only [Pi.add_apply, shiftSum_apply]
    rw [show j + (k + e) = j + e + k by abel, show j + (k - e) = j - e + k by abel]
  have h := chebD_apply_of_recurrence (shiftSum e : Module.End F2 (G → M)) e
    (fun k j => f (j + k)) hu n 0
  have h0 : (fun j => f (j + 0)) = f := by funext j; rw [add_zero]
  rw [h0] at h
  rw [h]
  simp only [Pi.add_apply, zero_add, zero_sub, ← sub_eq_add_neg]

end ShiftSum

section PerSol

variable {M : Type*} [AddCommGroup M] [Module F2 M]

/-- The **solutions along a cycle**: functions `r : ℤ_n → M` with values in `W` and
`r (j + 1) + r (j - 1) = ψ (r j)`. For `ψ` the shift sum of the remaining axes this is the space
of solutions of `X r = ψ r` (review §4.6, L617–623; Bravyi–Leemhuis–Terhal, arXiv:1006.4871). -/
def perSol (n : ℕ) (ψ : Module.End F2 M) (W : Submodule F2 M) : Submodule F2 (ZMod n → M) where
  carrier := {r | (∀ j, r j ∈ W) ∧ ∀ j, r (j + 1) + r (j - 1) = ψ (r j)}
  add_mem' {r s} hr hs := ⟨fun j => W.add_mem (hr.1 j) (hs.1 j), fun j => by
    simp only [Pi.add_apply, map_add, ← hr.2 j, ← hs.2 j]; abel⟩
  zero_mem' := ⟨fun _ => W.zero_mem, fun _ => by simp⟩
  smul_mem' c r hr := ⟨fun j => W.smul_mem c (hr.1 j), fun j => by
    simp only [Pi.smul_apply, map_smul, ← hr.2 j, smul_add]⟩

/-- Membership in the solutions along a cycle (review §4.6, L617–623). -/
theorem mem_perSol {n : ℕ} {ψ : Module.End F2 M} {W : Submodule F2 M} {r : ZMod n → M} :
    r ∈ perSol n ψ W ↔ (∀ j, r j ∈ W) ∧ ∀ j, r (j + 1) + r (j - 1) = ψ (r j) := Iff.rfl

/-- The sequence on `ℕ` with initial values `a`, `b` and `v (k + 2) = ψ (v (k + 1)) + v k`. -/
def seqOf (ψ : Module.End F2 M) (a b : M) : ℕ → M
  | 0 => a
  | 1 => b
  | k + 2 => ψ (seqOf ψ a b (k + 1)) + seqOf ψ a b k

/-- The recurrence of `seqOf` (review §4.6, L623). -/
theorem seqOf_add_two (ψ : Module.End F2 M) (a b : M) (k : ℕ) :
    seqOf ψ a b (k + 2) = ψ (seqOf ψ a b (k + 1)) + seqOf ψ a b k := rfl

/-- The sequence `seqOf` stays in a `ψ`-invariant subspace containing its initial values
(review §4.6, L623). -/
theorem seqOf_mem {ψ : Module.End F2 M} {N : Submodule F2 M} (hN : ∀ w ∈ N, ψ w ∈ N)
    {a b : M} (ha : a ∈ N) (hb : b ∈ N) (k : ℕ) : seqOf ψ a b k ∈ N := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact ha
    | 1, _ => exact hb
    | k + 2, ih => exact N.add_mem (hN _ (ih (k + 1) (by omega))) (ih k (by omega))

/-- Dickson transfer for the sequence on `ℕ`: `D_n(ψ) (v k) = v (k + n) + v (k - n)` for
`n ≤ k`. -/
theorem chebD_seqOf (ψ : Module.End F2 M) (a b : M) (n : ℕ) :
    ∀ k, n ≤ k → chebD ψ n (seqOf ψ a b k) = seqOf ψ a b (k + n) + seqOf ψ a b (k - n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => intro k _; simp [add_self_eq_zero]
    | 1, _ =>
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [chebD_one, Nat.add_sub_cancel]
      rw [show m + 1 + 1 = m + 2 by omega, seqOf_add_two, add_assoc, add_self_eq_zero,
        add_zero]
    | n + 2, ih =>
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + n + 2 := ⟨k - n - 2, by omega⟩
      rw [chebD_add_two, LinearMap.add_apply, mul_apply_eq_comp,
        ih (n + 1) (by omega) _ (by omega), ih n (by omega) _ (by omega), map_add]
      have e1 : seqOf ψ a b (m + n + 2 + (n + 2)) =
          ψ (seqOf ψ a b (m + n + 2 + (n + 1))) + seqOf ψ a b (m + n + 2 + n) := by
        rw [show m + n + 2 + (n + 2) = (m + n + 2 + n) + 2 by omega, seqOf_add_two,
          show m + n + 2 + n + 1 = m + n + 2 + (n + 1) by omega]
      have e2 : seqOf ψ a b (m + n + 2 - n) =
          ψ (seqOf ψ a b (m + n + 2 - (n + 1))) + seqOf ψ a b (m + n + 2 - (n + 2)) := by
        rw [show m + n + 2 - n = m + 2 by omega, show m + n + 2 - (n + 1) = m + 1 by omega,
          show m + n + 2 - (n + 2) = m by omega, seqOf_add_two]
      rw [e1, e2]
      exact add_cancel_mid _ _ _ _

end PerSol

section PerSolDim

variable {M : Type*} [AddCommGroup M] [Module F2 M]

/-- A solution on the cycle `ℤ_{2L}` takes its values in `ker D_L(ψ)`: `D_L(ψ) (r j) =
r (j + L) + r (j - L) = 0` because `j + L = j - L` (review §4.6, L623; Bravyi–Leemhuis–Terhal,
arXiv:1006.4871). -/
theorem chebD_apply_eq_zero_of_mem_perSol {L : ℕ} {ψ : Module.End F2 M} {W : Submodule F2 M}
    {r : ZMod (2 * L) → M} (hr : r ∈ perSol (2 * L) ψ W) (j : ZMod (2 * L)) :
    chebD ψ L (r j) = 0 := by
  rw [chebD_apply_of_recurrence ψ 1 r hr.2 L j]
  have : j + L • (1 : ZMod (2 * L)) = j - L • 1 := by
    rw [sub_eq_add_neg, nsmul_one, add_right_inj, eq_neg_iff_add_eq_zero, ← two_mul]
    exact_mod_cast ZMod.natCast_self (2 * L)
  rw [this, add_self_eq_zero]

/-- A solution on `ℤ_n` vanishing at `0` and `1` vanishes (the recurrence determines it). -/
theorem eq_zero_of_mem_perSol {n : ℕ} [NeZero n] {ψ : Module.End F2 M} {W : Submodule F2 M}
    {r : ZMod n → M} (hr : r ∈ perSol n ψ W) (h0 : r 0 = 0) (h1 : r 1 = 0) : r = 0 := by
  have key : ∀ t : ℕ, r t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      match t, ih with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
      | t + 2, ih =>
        have h := hr.2 ((t + 1 : ℕ) : ZMod n)
        rw [show ((t + 1 : ℕ) : ZMod n) + 1 = ((t + 2 : ℕ) : ZMod n) by push_cast; ring,
          show ((t + 1 : ℕ) : ZMod n) - 1 = ((t : ℕ) : ZMod n) by push_cast; ring,
          ih (t + 1) (by omega), ih t (by omega), map_zero, add_zero] at h
        exact h
  funext j
  rw [← ZMod.natCast_zmod_val j]
  exact key _

/-- A `2L`-periodic sequence is invariant under shifts by multiples of `2L`. -/
theorem seqOf_add_mul (ψ : Module.End F2 M) (a b : M) (L : ℕ)
    (hper : ∀ k, seqOf ψ a b (k + 2 * L) = seqOf ψ a b k) (m q : ℕ) :
    seqOf ψ a b (m + 2 * L * q) = seqOf ψ a b m := by
  induction q with
  | zero => simp
  | succ q ih => rw [show m + 2 * L * (q + 1) = (m + 2 * L * q) + 2 * L by ring, hper, ih]

/-- Every pair of initial values in `W ∩ ker D_L(ψ)` (with `W` invariant under `ψ`) extends to a
solution on the cycle `ℤ_{2L}` (review §4.6, L623; Bravyi–Leemhuis–Terhal, arXiv:1006.4871). -/
theorem exists_mem_perSol {L : ℕ} [NeZero L] {ψ : Module.End F2 M} {W : Submodule F2 M}
    (hW : ∀ w ∈ W, ψ w ∈ W) {a b : M} (ha : a ∈ W ⊓ LinearMap.ker (chebD ψ L))
    (hb : b ∈ W ⊓ LinearMap.ker (chebD ψ L)) :
    ∃ r ∈ perSol (2 * L) ψ W, r 0 = a ∧ r 1 = b := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have : NeZero (2 * L) := ⟨by omega⟩
  set N := W ⊓ LinearMap.ker (chebD ψ L)
  have hN : ∀ w ∈ N, ψ w ∈ N := by
    intro w hw
    refine ⟨hW w hw.1, ?_⟩
    change ψ w ∈ LinearMap.ker (chebD ψ L)
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← (commute_chebD ψ L).eq,
      mul_apply_eq_comp, LinearMap.mem_ker.mp hw.2, map_zero]
  set v := seqOf ψ a b
  have hv : ∀ k, v k ∈ N := seqOf_mem hN ha hb
  have hper : ∀ k, v (k + 2 * L) = v k := by
    intro k
    have h := chebD_seqOf ψ a b L (k + L) (by omega)
    rw [LinearMap.mem_ker.mp (hv (k + L)).2, show k + L + L = k + 2 * L by omega,
      Nat.add_sub_cancel] at h
    exact eq_of_add_eq_zero h.symm
  have hmod : ∀ k, v (k % (2 * L)) = v k := by
    intro k
    conv_rhs => rw [← Nat.mod_add_div k (2 * L)]
    exact (seqOf_add_mul ψ a b L hper _ _).symm
  refine ⟨fun j => v j.val, ⟨fun j => (hv _).1, fun j => ?_⟩, by simp [v, seqOf], ?_⟩
  · set t := j.val
    have hj : j = (t : ZMod (2 * L)) := (ZMod.natCast_zmod_val j).symm
    have hjm : j - 1 = ((t + (2 * L - 1) : ℕ) : ZMod (2 * L)) := by
      rw [hj, Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_self]
      push_cast; ring
    have hjp : j + 1 = ((t + 1 : ℕ) : ZMod (2 * L)) := by rw [hj]; push_cast; ring
    simp only
    rw [hjm, hjp, ZMod.val_natCast, ZMod.val_natCast, hmod, hmod]
    have hrec : v (t + (2 * L - 1) + 2) = ψ (v (t + (2 * L - 1) + 1)) + v (t + (2 * L - 1)) :=
      seqOf_add_two ψ a b (t + (2 * L - 1))
    rw [show t + (2 * L - 1) + 2 = (t + 1) + 2 * L by omega,
      show t + (2 * L - 1) + 1 = t + 2 * L by omega, hper, hper] at hrec
    rw [hrec]
    calc ψ (v t) + v (t + (2 * L - 1)) + v (t + (2 * L - 1))
        = ψ (v t) + (v (t + (2 * L - 1)) + v (t + (2 * L - 1))) := add_assoc _ _ _
      _ = ψ (v t) := by rw [add_self_eq_zero, add_zero]
  · have : (1 : ZMod (2 * L)) = ((1 : ℕ) : ZMod (2 * L)) := Nat.cast_one.symm
    simp only
    rw [this, ZMod.val_natCast, hmod]
    rfl

variable [FiniteDimensional F2 M]

/-- **Transfer along a cycle** (Bravyi–Leemhuis–Terhal, arXiv:1006.4871, count of the Chamon
code; review §4.6, L623): for `ψ` an operator and `W` a `ψ`-invariant subspace, the solutions on
`ℤ_{2L}` of `r (j + 1) + r (j - 1) = ψ (r j)` with values in `W` form a space of dimension
`2 dim (W ∩ ker D_L(ψ))`: `r ↦ (r 0, r 1)` is an isomorphism onto `(W ∩ ker D_L(ψ))²`. -/
theorem finrank_perSol (L : ℕ) [NeZero L] (ψ : Module.End F2 M) (W : Submodule F2 M)
    (hW : ∀ w ∈ W, ψ w ∈ W) :
    finrank F2 (perSol (2 * L) ψ W) = 2 * finrank F2 ↥(W ⊓ LinearMap.ker (chebD ψ L)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have : NeZero (2 * L) := ⟨by omega⟩
  set N := W ⊓ LinearMap.ker (chebD ψ L)
  have hmem : ∀ r : perSol (2 * L) ψ W, ∀ j, (r : ZMod (2 * L) → M) j ∈ N := fun r j =>
    ⟨r.property.1 j, LinearMap.mem_ker.mpr (chebD_apply_eq_zero_of_mem_perSol r.property j)⟩
  let Φ : perSol (2 * L) ψ W →ₗ[F2] N × N :=
    { toFun := fun r => (⟨(r : ZMod (2 * L) → M) 0, hmem r 0⟩, ⟨(r : ZMod (2 * L) → M) 1,
        hmem r 1⟩)
      map_add' := fun r s => rfl
      map_smul' := fun c r => rfl }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    have h0 := congrArg (fun p => ((p.1 : N) : M)) hr
    have h1 := congrArg (fun p => ((p.2 : N) : M)) hr
    exact Subtype.ext (eq_zero_of_mem_perSol r.property h0 h1)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨r, hr, h0, h1⟩ := exists_mem_perSol hW ha hb
    exact ⟨⟨r, hr⟩, Prod.ext (Subtype.ext h0) (Subtype.ext h1)⟩
  rw [(LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod]
  ring

end PerSolDim

section Translate

variable {M : Type*} [AddCommGroup M] [Module F2 M]

/-- Translates of a solution along the cycle are solutions (review §4.6, L617–623). -/
theorem translate_mem_perSol {n : ℕ} {ψ : Module.End F2 M} {W : Submodule F2 M}
    {r : ZMod n → M} (hr : r ∈ perSol n ψ W) (c : ZMod n) :
    (fun j => r (j + c)) ∈ perSol n ψ W := by
  refine ⟨fun j => hr.1 _, fun j => ?_⟩
  have h := hr.2 (j + c)
  rwa [show j + c + 1 = j + 1 + c by abel, show j + c - 1 = j - 1 + c by abel] at h

/-- The solutions along the cycle are invariant under the shift sum along the cycle (review
§4.6, L617–623). -/
theorem shiftSum_mem_perSol {n : ℕ} {ψ : Module.End F2 M} {W : Submodule F2 M}
    {r : ZMod n → M} (hr : r ∈ perSol n ψ W) (e : ZMod n) :
    shiftSum e r ∈ perSol n ψ W := by
  have h := (perSol n ψ W).add_mem (translate_mem_perSol hr e) (translate_mem_perSol hr (-e))
  convert h using 1
  funext j
  simp [sub_eq_add_neg]

end Translate

section Periodic

/-- The **functions of period `p`** on `ℤ_n` with values in `𝔽₂` (review §4.6, L623: the
relations of the Chamon code reduce to these). -/
def perFun (n : ℕ) (p : ZMod n) : Submodule F2 (ZMod n → F2) where
  carrier := {f | ∀ j, f (j + p) = f j}
  add_mem' hf hg j := by simp only [Pi.add_apply, hf j, hg j]
  zero_mem' _ := rfl
  smul_mem' c f hf j := by simp only [Pi.smul_apply, hf j]

/-- Membership in the functions of period `p` (review §4.6, L623). -/
theorem mem_perFun {n : ℕ} {p : ZMod n} {f : ZMod n → F2} :
    f ∈ perFun n p ↔ ∀ j, f (j + p) = f j := Iff.rfl

/-- The **periods** of a function on a group: an additive subgroup. -/
def periods {G X : Type*} [AddGroup G] (f : G → X) : AddSubgroup G where
  carrier := {p | ∀ j, f (j + p) = f j}
  zero_mem' j := by rw [add_zero]
  add_mem' {p q} hp hq j := by rw [← add_assoc, hq, hp]
  neg_mem' {p} hp j := by
    show f (j + -p) = f j
    rw [← hp (j + -p), neg_add_cancel_right]

/-- A function of period `p` has every multiple of `p` as a period. -/
theorem perFun_apply_add_nsmul {n : ℕ} {p : ZMod n} {f : ZMod n → F2} (hf : f ∈ perFun n p)
    (j : ZMod n) (q : ℕ) : f (j + q • p) = f j := by
  induction q with
  | zero => simp
  | succ q ih => rw [succ_nsmul, ← add_assoc, hf, ih]

/-- **Functions of period `d` on `ℤ_n`**, `d ∣ n`, form a space of dimension `d`: they are the
functions pulled back along `ℤ_n → ℤ_d` (review §4.6, L623; the last step of the count of
Bravyi–Leemhuis–Terhal, arXiv:1006.4871). -/
theorem finrank_perFun (n d : ℕ) [NeZero n] (hd : d ∣ n) (hd0 : 0 < d) :
    finrank F2 (perFun n d) = d := by
  have : NeZero d := ⟨by omega⟩
  let φ : (ZMod d → F2) →ₗ[F2] (ZMod n → F2) :=
    LinearMap.funLeft F2 F2 (ZMod.castHom hd (ZMod d))
  have hinj : Function.Injective φ :=
    LinearMap.funLeft_injective_of_surjective _ _ _ (ZMod.ringHom_surjective _)
  have hrange : LinearMap.range φ = perFun n d := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩ j
      simp [φ, LinearMap.funLeft_apply, map_add, map_natCast]
    · intro f hf
      refine ⟨fun k => f (k.val : ZMod n), ?_⟩
      funext j
      simp only [φ, LinearMap.funLeft_apply, ZMod.castHom_apply,
        ZMod.cast_eq_val, ZMod.val_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val j, ← Nat.mod_add_div j.val d]
      rw [Nat.cast_add, Nat.cast_mul, mul_comm, ← nsmul_eq_mul, perFun_apply_add_nsmul hf]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    ZMod.card]

end Periodic

section Torus

/-- The kernel of `D_a(Z)` on `ℤ_n`, `Z` the shift sum: `D_a(Z) f (j) = f (j + a) + f (j - a)`,
so `f` is in the kernel exactly when it has period `2a` (review §4.6, L623). -/
theorem mem_ker_chebD_shiftSum {n : ℕ} (a : ℕ) (f : ZMod n → F2) :
    f ∈ LinearMap.ker (chebD (shiftSum (1 : ZMod n)) a) ↔
      ∀ j, f (j + ((2 * a : ℕ) : ZMod n)) = f j := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j
    have := congrFun h (j + a)
    rw [chebD_shiftSum_apply, nsmul_one, add_sub_cancel_right, Pi.zero_apply] at this
    rw [← eq_of_add_eq_zero this]
    congr 1
    push_cast; ring
  · intro h
    funext j
    rw [chebD_shiftSum_apply, nsmul_one, Pi.zero_apply]
    have := h (j - a)
    rw [show j - (a : ZMod n) + ((2 * a : ℕ) : ZMod n) = j + a by push_cast; ring] at this
    rw [this, add_self_eq_zero]

/-- **Two periods on a cycle** (review §4.6, L623; Bravyi–Leemhuis–Terhal, arXiv:1006.4871): on
`ℤ_{2L}`, a function has the periods `2a` and `2b` exactly when it has the period
`2 gcd(a, b, L)` (Bézout's identity). -/
theorem ker_chebD_inf_ker_chebD (L a b : ℕ) :
    LinearMap.ker (chebD (shiftSum (1 : ZMod (2 * L))) a) ⊓
        LinearMap.ker (chebD (shiftSum (1 : ZMod (2 * L))) b) =
      perFun (2 * L) ((2 * Nat.gcd (Nat.gcd a b) L : ℕ) : ZMod (2 * L)) := by
  set g := Nat.gcd (Nat.gcd a b) L
  ext f
  rw [Submodule.mem_inf, mem_ker_chebD_shiftSum, mem_ker_chebD_shiftSum, mem_perFun]
  change ((2 * a : ℕ) : ZMod (2 * L)) ∈ periods f ∧ ((2 * b : ℕ) : ZMod (2 * L)) ∈ periods f ↔
    ((2 * g : ℕ) : ZMod (2 * L)) ∈ periods f
  constructor
  · rintro ⟨ha, hb⟩
    have hL : ((2 * L : ℕ) : ZMod (2 * L)) ∈ periods f := by
      rw [ZMod.natCast_self]; exact (periods f).zero_mem
    have hg : (g : ℤ) = a * (Nat.gcdA a b * Nat.gcdA (Nat.gcd a b) L) +
        b * (Nat.gcdB a b * Nat.gcdA (Nat.gcd a b) L) + L * Nat.gcdB (Nat.gcd a b) L := by
      rw [Nat.gcd_eq_gcd_ab (Nat.gcd a b) L, Nat.gcd_eq_gcd_ab a b]; ring
    have : ((2 * g : ℕ) : ZMod (2 * L)) =
        (Nat.gcdA a b * Nat.gcdA (Nat.gcd a b) L) • ((2 * a : ℕ) : ZMod (2 * L)) +
        (Nat.gcdB a b * Nat.gcdA (Nat.gcd a b) L) • ((2 * b : ℕ) : ZMod (2 * L)) +
        Nat.gcdB (Nat.gcd a b) L • ((2 * L : ℕ) : ZMod (2 * L)) := by
      have h2 := congrArg (fun z : ℤ => ((2 * z : ℤ) : ZMod (2 * L))) hg
      simp only [zsmul_eq_mul] at h2 ⊢
      push_cast at h2 ⊢
      rw [h2]; ring
    rw [this]
    exact add_mem (add_mem (zsmul_mem ha _) (zsmul_mem hb _)) (zsmul_mem hL _)
  · intro hg
    have hdvd : ∀ c, g ∣ c → ((2 * c : ℕ) : ZMod (2 * L)) ∈ periods f := by
      rintro c ⟨q, rfl⟩
      have : ((2 * (g * q) : ℕ) : ZMod (2 * L)) = q • ((2 * g : ℕ) : ZMod (2 * L)) := by
        rw [nsmul_eq_mul]; push_cast; ring
      rw [this]
      exact nsmul_mem hg q
    exact ⟨hdvd a ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)),
      hdvd b ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))⟩

/-- The planar solutions: `m : ℤ_{2L₂} → ℤ_{2L₃} → 𝔽₂` with `Y m = Z m` (review §4.6,
L617–623). -/
abbrev planeSol (L₂ L₃ : ℕ) : Submodule F2 (ZMod (2 * L₂) → ZMod (2 * L₃) → F2) :=
  perSol (2 * L₂) (shiftSum (1 : ZMod (2 * L₃))) ⊤

/-- The **solutions on the torus**: `r : ℤ_{2L₁} → ℤ_{2L₂} → ℤ_{2L₃} → 𝔽₂` with
`X r = Y r = Z r`, `X`, `Y`, `Z` the shift sums along the three axes. Restricted to the odd sites
these are the relations among the generators of the Chamon code (review §4.6, L617–623;
Bravyi–Leemhuis–Terhal, arXiv:1006.4871). -/
abbrev torusSol (L₁ L₂ L₃ : ℕ) :
    Submodule F2 (ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2) :=
  perSol (2 * L₁) (shiftSum (1 : ZMod (2 * L₂))) (planeSol L₂ L₃)

/-- On the planar solutions, `D_n(Y)` acts as `D_n(Z)` pointwise. -/
theorem planeSol_inf_ker (L₁ L₂ L₃ : ℕ) :
    planeSol L₂ L₃ ⊓ LinearMap.ker (chebD (shiftSum (1 : ZMod (2 * L₂))) L₁) =
      perSol (2 * L₂) (shiftSum (1 : ZMod (2 * L₃)))
        (LinearMap.ker (chebD (shiftSum (1 : ZMod (2 * L₃))) L₁)) := by
  ext m
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_perSol, mem_perSol]
  constructor
  · rintro ⟨⟨-, hrec⟩, hker⟩
    refine ⟨fun j => ?_, hrec⟩
    rw [LinearMap.mem_ker, chebD_apply_of_recurrence _ 1 m hrec]
    have hk := congrFun hker j
    rwa [chebD_shiftSum_apply] at hk
  · rintro ⟨hker, hrec⟩
    refine ⟨⟨fun _ => Submodule.mem_top, hrec⟩, ?_⟩
    funext j
    rw [chebD_shiftSum_apply, ← chebD_apply_of_recurrence _ 1 m hrec]
    exact LinearMap.mem_ker.mp (hker j)

/-- **Solutions of `X r = Y r = Z r` on the `2L₁ × 2L₂ × 2L₃` torus over `𝔽₂`**: a space of
dimension `8 gcd(L₁, L₂, L₃)` (Bravyi–Leemhuis–Terhal, arXiv:1006.4871, count of the Chamon
code; review §4.6, L623). Transfer along axis `1`, then along axis `2`, then the periods along
axis `3`. -/
theorem finrank_torusSol (L₁ L₂ L₃ : ℕ) [NeZero L₁] [NeZero L₂] [NeZero L₃] :
    finrank F2 (torusSol L₁ L₂ L₃) = 8 * Nat.gcd (Nat.gcd L₁ L₂) L₃ := by
  have h3 : 0 < L₃ := Nat.pos_of_ne_zero (NeZero.ne L₃)
  have : NeZero (2 * L₃) := ⟨by omega⟩
  have hY : ∀ m ∈ planeSol L₂ L₃, shiftSum (1 : ZMod (2 * L₂)) m ∈ planeSol L₂ L₃ :=
    fun m hm => shiftSum_mem_perSol hm 1
  have hZ : ∀ w : ZMod (2 * L₃) → F2,
      w ∈ LinearMap.ker (chebD (shiftSum (1 : ZMod (2 * L₃))) L₁) →
      shiftSum (1 : ZMod (2 * L₃)) w ∈
        LinearMap.ker (chebD (shiftSum (1 : ZMod (2 * L₃))) L₁) := by
    intro w hw
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← (commute_chebD _ L₁).eq,
      mul_apply_eq_comp, LinearMap.mem_ker.mp hw, map_zero]
  rw [torusSol, finrank_perSol L₁ _ _ hY, planeSol_inf_ker, finrank_perSol L₂ _ _ hZ,
    ker_chebD_inf_ker_chebD, finrank_perFun (2 * L₃) _ (Nat.mul_dvd_mul_left 2
      (Nat.gcd_dvd_right _ _)) (by
        have := Nat.gcd_pos_of_pos_right (Nat.gcd L₁ L₂) h3; omega)]
  ring

end Torus

end CycleTransfer
