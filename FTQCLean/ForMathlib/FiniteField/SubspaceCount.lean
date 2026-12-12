/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.QBinomial
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.LinearCombination

/-!
# Counting subspaces over a finite field

The number of `k`-dimensional subspaces of an `n`-dimensional vector space over `𝔽_q` is the
Gaussian binomial coefficient `[n, k]_q`.

* `QBinomial.qbinom_mul_prod` : `[n, k]_q ∏_{j < k} (q^{j+1} - 1) = ∏_{i < k} (q^{n-i} - 1)`
  (in any commutative ring).
* `SubspaceCount.card_mul_prod` : `#Gr(k, V) · ∏_{i<k} (q^k - q^i) = ∏_{i<k} (q^n - q^i)`
  (ordered bases counted two ways).
* `SubspaceCount.card_grassmannian` : `#Gr(k, V) = [n, k]_q`.
-/

open Finset

namespace QBinomial

variable {R : Type*} [CommRing R]

/-- `[n, k]_q · (q-1)(q²-1)⋯(q^k-1) = (q^n-1)(q^{n-1}-1)⋯(q^{n-k+1}-1)`. -/
theorem qbinom_mul_prod (q : R) (n k : ℕ) :
    qbinom q n k * ∏ j ∈ range k, (q ^ (j + 1) - 1) = ∏ i ∈ range k, (q ^ (n - i) - 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qbinom_zero_right]
    | succ k =>
      rw [qbinom_eq_zero_of_lt q (Nat.succ_pos k), zero_mul]
      exact (prod_eq_zero (mem_range.mpr (Nat.succ_pos k)) (by simp)).symm
  | succ n ih =>
    cases k with
    | zero => simp [qbinom_zero_right]
    | succ k =>
      by_cases hk : n < k
      · rw [qbinom_eq_zero_of_lt q (by omega), zero_mul]
        exact (prod_eq_zero (mem_range.mpr (show n + 1 < k + 1 by omega)) (by simp)).symm
      · push Not at hk
        have hF1 : ∏ i ∈ range (k + 1), (q ^ (n + 1 - i) - 1) =
            (∏ i ∈ range k, (q ^ (n - i) - 1)) * (q ^ (n + 1) - 1) := by
          rw [prod_range_succ']
          simp only [Nat.sub_zero]
          congr 1
          refine prod_congr rfl fun i _ => ?_
          congr 2
          omega
        have hF2 : ∏ i ∈ range (k + 1), (q ^ (n - i) - 1) =
            (∏ i ∈ range k, (q ^ (n - i) - 1)) * (q ^ (n - k) - 1) := prod_range_succ _ _
        have hpow : q ^ (n - k) * q ^ (k + 1) = q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hF1, qbinom_succ_succ, prod_range_succ]
        have h1 := ih k
        have h2 := ih (k + 1)
        rw [hF2, prod_range_succ] at h2
        linear_combination (q ^ (n - k) * (q ^ (k + 1) - 1)) * h1 + h2 +
          (∏ i ∈ range k, (q ^ (n - i) - 1)) * hpow

theorem qbinom_natCast (q n k : ℕ) : ((qbinom q n k : ℕ) : R) = qbinom (q : R) n k := by
  simp [qbinom]

end QBinomial

namespace SubspaceCount

open Module Submodule

variable (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- The Grassmannian of `k`-dimensional subspaces. -/
def Gr (k : ℕ) : Type _ := {W : Submodule K V // finrank K W = k}

variable {K V}

/-- The `k`-tuples spanning a given `k`-dimensional subspace `W` are the ordered bases of `W`. -/
noncomputable def fiberEquiv {k : ℕ} (W : Gr K V k) :
    {x : {s : Fin k → V // LinearIndependent K s} //
        (⟨span K (Set.range x.1), by rw [finrank_span_eq_card x.2, Fintype.card_fin]⟩ :
          Gr K V k) = W} ≃
      {t : Fin k → W.1 // LinearIndependent K t} where
  toFun x := ⟨fun i => ⟨x.1.1 i, by
      rw [← congrArg Subtype.val x.2]; exact subset_span (Set.mem_range_self i)⟩,
    LinearIndependent.of_comp W.1.subtype x.1.2⟩
  invFun t := ⟨⟨fun i => (t.1 i : V), t.2.map' W.1.subtype (ker_subtype _)⟩, by
    apply Subtype.ext
    change span K (Set.range (W.1.subtype ∘ t.1)) = W.1
    have htop : span K (Set.range t.1) = ⊤ :=
      t.2.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, W.2])
    rw [Set.range_comp, ← map_span, htop, map_subtype_top]⟩
  left_inv x := by rfl
  right_inv t := by rfl

theorem card_mul_prod (k : ℕ) (hk : k ≤ finrank K V) :
    Nat.card (Gr K V k) * ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) =
      ∏ i : Fin k, (Fintype.card K ^ finrank K V - Fintype.card K ^ i.val) := by
  classical
  have : Finite (Gr K V k) := by
    unfold Gr; infer_instance
  let _ := Fintype.ofFinite (Gr K V k)
  let f : {s : Fin k → V // LinearIndependent K s} → Gr K V k := fun x =>
    ⟨span K (Set.range x.1), by rw [finrank_span_eq_card x.2, Fintype.card_fin]⟩
  rw [← card_linearIndependent hk, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have hfib : ∀ W : Gr K V k, Nat.card {x // f x = W} =
      ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) := by
    intro W
    rw [show Nat.card {x // f x = W} = Nat.card {t : Fin k → W.1 // LinearIndependent K t} from
      Nat.card_congr (fiberEquiv W), card_linearIndependent (by rw [W.2]), W.2]
  rw [sum_congr rfl fun W _ => hfib W, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

omit [Fintype K] [Finite V] in
/-- `∏_{i<k} (q^m - q^i) = (∏_{i<k} q^i) · ∏_{i<k} (q^{m-i} - 1)` for `k ≤ m`, cast to `ℤ`. -/
lemma prod_cast (q m k : ℕ) (hq : 1 ≤ q) (hk : k ≤ m) :
    ((∏ i : Fin k, (q ^ m - q ^ i.val) : ℕ) : ℤ) =
      (∏ i ∈ range k, (q : ℤ) ^ i) * ∏ i ∈ range k, ((q : ℤ) ^ (m - i) - 1) := by
  rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => ((q ^ m - q ^ i : ℕ) : ℤ)),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by have := mem_range.mp hi; omega
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq hi'), mul_sub, mul_one, ← pow_add,
    Nat.add_sub_cancel' hi']
  push_cast; ring

/-- **The number of `k`-dimensional subspaces of `V ≅ 𝔽_q^n` is `[n, k]_q`.** -/
theorem card_grassmannian (k : ℕ) (hk : k ≤ finrank K V) :
    Nat.card (Gr K V k) = QBinomial.qbinom (Fintype.card K) (finrank K V) k := by
  set q := Fintype.card K with hqdef
  set n := finrank K V
  have hq : 1 < q := Fintype.one_lt_card
  have h := congrArg (fun x : ℕ => (x : ℤ)) (card_mul_prod (K := K) (V := V) k hk)
  simp only [Nat.cast_mul] at h
  rw [prod_cast q k k hq.le le_rfl, prod_cast q n k hq.le hk] at h
  have hP : ∏ j ∈ range k, ((q : ℤ) ^ (j + 1) - 1) = ∏ i ∈ range k, ((q : ℤ) ^ (k - i) - 1) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 2; omega
  have hid := QBinomial.qbinom_mul_prod (q : ℤ) n k
  rw [hP] at hid
  rw [← hid] at h
  have hQ : (∏ i ∈ range k, (q : ℤ) ^ i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))
  have hP0 : ∏ i ∈ range k, ((q : ℤ) ^ (k - i) - 1) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have hi' := mem_range.mp hi
    have : (1 : ℤ) < (q : ℤ) ^ (k - i) :=
      one_lt_pow₀ (by exact_mod_cast hq) (by omega)
    linarith
  have hfinal : ((Nat.card (Gr K V k) : ℕ) : ℤ) = QBinomial.qbinom (q : ℤ) n k := by
    have h' : ((Nat.card (Gr K V k) : ℤ) - QBinomial.qbinom (q : ℤ) n k) *
        ((∏ i ∈ range k, (q : ℤ) ^ i) * ∏ i ∈ range k, ((q : ℤ) ^ (k - i) - 1)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · linarith
    · exact absurd h1 (mul_ne_zero hQ hP0)
  rw [← QBinomial.qbinom_natCast] at hfinal
  exact_mod_cast hfinal

end SubspaceCount
