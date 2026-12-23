/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Shamir's threshold secret sharing

Over a field `F`, the dealer hides a secret `s` as the constant term of a random polynomial
`f(X) = s + c₀ X + ⋯ + c_{k-1} X^k` of degree at most `k`, and hands party `x ≠ 0` the share
`f(x)`. The threshold is `k + 1`:

* `Shamir.reconstruct`: any `k + 1` shares determine the polynomial, hence the secret.
* `Shamir.card_consistent`: (**perfect secrecy**) for any `k` nonzero evaluation points, any
  secret `s` and any purported share values, exactly one randomness vector `c` is consistent.
  Hence under uniform `c` the joint distribution of any `k` shares is uniform and independent of
  the secret.
* `Shamir.shares_bijective`: for a fixed secret, the map from randomness to `k` shares is a
  bijection.

## References

* A. Shamir, *How to share a secret*, Comm. ACM 22 (1979).
-/

open Polynomial Finset

namespace Shamir

variable {F : Type*} [Field F] {k : ℕ}

/-- The dealer's polynomial `s + ∑ᵢ cᵢ X^(i+1)`. -/
noncomputable def poly (s : F) (c : Fin k → F) : F[X] := C s + ∑ i, C (c i) * X ^ (i.val + 1)

/-- The share of party `x`. -/
def share (s : F) (c : Fin k → F) (x : F) : F := s + ∑ i, c i * x ^ (i.val + 1)

theorem eval_poly (s : F) (c : Fin k → F) (x : F) : (poly s c).eval x = share s c x := by
  simp [poly, share, eval_finsetSum]

theorem coeff_poly_zero (s : F) (c : Fin k → F) : (poly s c).coeff 0 = s := by
  simp [poly]

theorem coeff_poly_succ (s : F) (c : Fin k → F) (i : Fin k) :
    (poly s c).coeff (i.val + 1) = c i := by
  simp only [poly, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [Fin.val_inj]

theorem degree_poly_lt (s : F) (c : Fin k → F) : (poly s c).degree < (k + 1 : ℕ) := by
  have : (poly s c).degree ≤ k := by
    refine (degree_add_le _ _).trans (max_le (degree_C_le.trans (by exact_mod_cast k.zero_le)) ?_)
    refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ => (degree_C_mul_X_pow_le _ _).trans ?_)
    exact_mod_cast (show i.val + 1 ≤ k from i.isLt)
  exact this.trans_lt (by exact_mod_cast k.lt_succ_self)

/-- **Reconstruction.** Two dealings agreeing on at least `k + 1` points are identical. -/
theorem reconstruct {S : Finset F} (hS : k + 1 ≤ S.card) {s s' : F} {c c' : Fin k → F}
    (h : ∀ x ∈ S, share s c x = share s' c' x) : s = s' ∧ c = c' := by
  have hp : poly s c = poly s' c' := by
    refine eq_of_degrees_lt_of_eval_finset_eq S ?_ ?_ fun x hx => ?_
    · exact (degree_poly_lt s c).trans_le (by exact_mod_cast hS)
    · exact (degree_poly_lt s' c').trans_le (by exact_mod_cast hS)
    · rw [eval_poly, eval_poly, h x hx]
  refine ⟨?_, funext fun i => ?_⟩
  · rw [← coeff_poly_zero s c, hp, coeff_poly_zero]
  · rw [← coeff_poly_succ s c i, hp, coeff_poly_succ]

/-- **The secret is recoverable** from any `k + 1` shares. -/
theorem secret_eq {S : Finset F} (hS : k + 1 ≤ S.card) {s s' : F} {c c' : Fin k → F}
    (h : ∀ x ∈ S, share s c x = share s' c' x) : s = s' :=
  (reconstruct hS h).1

/-- Existence of a consistent dealing for any secret and any values on `k` nonzero points. -/
theorem exists_consistent {T : Finset F} (hT : T.card = k) (h0 : (0 : F) ∉ T) (s : F)
    (v : F → F) : ∃ c : Fin k → F, ∀ x ∈ T, share s c x = v x := by
  classical
  set r : F → F := fun x => if x = 0 then s else v x
  set p := Lagrange.interpolate (insert 0 T) id r
  have hinj : Set.InjOn id ((insert (0 : F) T : Finset F) : Set F) := Set.injOn_id _
  have hdeg : p.degree < (k + 1 : ℕ) := by
    have := Lagrange.degree_interpolate_lt (r := r) hinj
    rwa [card_insert_of_notMem h0, hT] at this
  have hev : ∀ x ∈ insert (0 : F) T, p.eval x = r x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) r hinj hx
  refine ⟨fun i => p.coeff (i.val + 1), fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  have hp0 : p.coeff 0 = s := by
    rw [coeff_zero_eq_eval_zero, hev 0 (mem_insert_self _ _)]; simp [r]
  have hpe : p = poly s (fun i : Fin k => p.coeff (i.val + 1)) := by
    ext n
    rcases n with _ | m
    · rw [hp0, coeff_poly_zero]
    · by_cases hm : m < k
      · exact (coeff_poly_succ s (fun i : Fin k => p.coeff (i.val + 1)) ⟨m, hm⟩).symm
      · have hlt : ((k + 1 : ℕ) : WithBot ℕ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega)
        rw [coeff_eq_zero_of_degree_lt (hdeg.trans_le hlt),
          coeff_eq_zero_of_degree_lt ((degree_poly_lt _ _).trans_le hlt)]
  have key : ∀ y, p.eval y = share s (fun i => p.coeff (i.val + 1)) y := fun y => by
    conv_lhs => rw [hpe]
    exact eval_poly _ _ _
  rw [← key, hev x (mem_insert_of_mem hx)]
  simp [r, hx0]

/-- **Perfect secrecy.** For `k` nonzero points, a secret and target share values, exactly one
randomness vector is consistent. -/
theorem card_consistent [Fintype F] [DecidableEq F] {T : Finset F} (hT : T.card = k)
    (h0 : (0 : F) ∉ T) (s : F) (v : F → F) :
    (univ.filter fun c : Fin k → F => ∀ x ∈ T, share s c x = v x).card = 1 := by
  obtain ⟨c, hc⟩ := exists_consistent hT h0 s v
  rw [card_eq_one]
  refine ⟨c, eq_singleton_iff_unique_mem.2 ⟨by simpa using hc, fun c' hc' => ?_⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hc'
  refine ((reconstruct (S := insert 0 T) (s := s) (s' := s)
    (by rw [card_insert_of_notMem h0, hT]) fun x hx => ?_).2)
  rcases mem_insert.1 hx with rfl | hx
  · simp [share]
  · rw [hc' x hx, hc x hx]

/-- For a fixed secret, the map from randomness to the shares at `k` nonzero points is a
bijection. -/
theorem shares_bijective {T : Finset F} (hT : T.card = k) (h0 : (0 : F) ∉ T) (s : F) :
    Function.Bijective fun (c : Fin k → F) (x : T) => share s c x := by
  classical
  refine ⟨fun c c' h => ?_, fun v => ?_⟩
  · refine (reconstruct (S := insert 0 T) (s := s) (s' := s)
      (by rw [card_insert_of_notMem h0, hT]) fun x hx => ?_).2
    rcases mem_insert.1 hx with rfl | hx
    · simp [share]
    · exact congrFun h ⟨x, hx⟩
  · obtain ⟨c, hc⟩ := exists_consistent hT h0 s (fun x => if hx : x ∈ T then v ⟨x, hx⟩ else 0)
    exact ⟨c, funext fun x => by change share s c x = v x; rw [hc x x.property]; simp⟩

end Shamir
