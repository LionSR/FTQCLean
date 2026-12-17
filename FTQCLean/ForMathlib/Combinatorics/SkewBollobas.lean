/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# The skew Bollobás theorem

**Theorem** (`SkewBollobas.card_le_choose`; Lovász 1977, Frankl 1982). Let
`(A₁, B₁), …, (A_m, B_m)` be pairs of finite sets with `|Aᵢ| = a`, `|Bᵢ| ≤ b`,
`Aᵢ ∩ Bᵢ = ∅`, and `Aᵢ ∩ Bⱼ ≠ ∅` whenever `i < j`. Then `m ≤ C(a + b, a)`.

Compared with Bollobás's theorem (`SetPairs`), only the pairs `i < j` need to cross.

**Proof** (the polynomial method). Label the ground set by distinct reals `t_v`. To `Aᵢ` attach
the coefficient vector `nᵢ ∈ ℝ^{a+1}` of `Pᵢ(T) = ∏_{u ∈ Aᵢ} (T - t_u)`, and to `Bⱼ` the
polynomial function `fⱼ(x) = ∏_{v ∈ Bⱼ} ∑ₖ xₖ t_vᵏ` on `ℝ^{a+1}`. Then
`fⱼ(nᵢ) = ∏_{v ∈ Bⱼ} Pᵢ(t_v)` vanishes iff `Aᵢ ∩ Bⱼ ≠ ∅`, so the matrix `(fⱼ(nᵢ))` is
triangular with nonzero diagonal and the restrictions of the `fⱼ` to `{nᵢ}` are linearly
independent (`SkewBollobas.linearIndependent`). They lie in the span of the monomials of degree
`b` in `a + 1` variables, indexed by `Sym (Fin (a + 1)) b`, which has `C(a + b, b)` elements;
lower degrees are absorbed using the leading coefficient `xₐ = 1` of the monic `Pᵢ`.

## References

* L. Lovász, *Flats in matroids and geometric graphs*, in Combinatorial Surveys (1977).
* P. Frankl, *An extremal problem for two families of sets*, European J. Combin. 3 (1982).
* L. Babai and P. Frankl, *Linear Algebra Methods in Combinatorics*, §5.1.
-/

open Finset Module Polynomial

namespace SkewBollobas

variable {ι : Type*} [Fintype ι] {m : ℕ} (A : Fin m → Finset ι) (a : ℕ)

/-- Distinct real labels of the ground set. -/
noncomputable def t (v : ι) : ℝ := (Fintype.equivFin ι v : ℕ)

theorem t_injective : Function.Injective (t (ι := ι)) := by
  intro v w h
  simp only [t, Nat.cast_inj] at h
  exact (Fintype.equivFin ι).injective (Fin.ext h)

/-- The polynomial with roots `t_u`, `u ∈ Aᵢ`. -/
noncomputable def P (i : Fin m) : ℝ[X] := ∏ u ∈ A i, (X - C (t u))

theorem P_monic (i : Fin m) : (P A i).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_P (i : Fin m) : (P A i).natDegree = #(A i) := by
  rw [P, natDegree_prod_of_monic _ _ fun u _ => monic_X_sub_C _]
  simp

theorem eval_P_eq_zero_iff (i : Fin m) (v : ι) : (P A i).eval (t v) = 0 ↔ v ∈ A i := by
  rw [P, eval_prod, prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun ⟨u, hu, h⟩ => t_injective h ▸ hu, fun h => ⟨v, h, rfl⟩⟩

/-- The coefficient vector of `Pᵢ`. -/
noncomputable def nv (i : Fin m) : Fin (a + 1) → ℝ := fun k => (P A i).coeff k

variable {A a}

theorem sum_nv (hA : ∀ i, #(A i) = a) (i : Fin m) (x : ℝ) :
    ∑ k : Fin (a + 1), x ^ (k : ℕ) * nv A a i k = (P A i).eval x := by
  rw [eval_eq_sum_range' (n := a + 1) (by rw [natDegree_P, hA]; omega), ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem nv_last (hA : ∀ i, #(A i) = a) (i : Fin m) : nv A a i (Fin.last a) = 1 := by
  have := (P_monic A i).leadingCoeff
  rw [leadingCoeff, natDegree_P, hA] at this
  simpa [nv] using this

variable (A a)

/-- The monomial `∏_{k ∈ S} xₖ`, evaluated at the points `nᵢ`. -/
noncomputable def mono {s : ℕ} (S : Sym (Fin (a + 1)) s) : Fin m → ℝ :=
  fun i => ((S : Multiset (Fin (a + 1))).map (nv A a i)).prod

/-- The span of the degree-`s` monomials, as functions on the points `nᵢ`. -/
noncomputable def W (s : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Set.range (mono A a (s := s)))

variable {A a}

theorem mul_mem {s : ℕ} (c : Fin (a + 1) → ℝ) {g : Fin m → ℝ} (hg : g ∈ W A a s) :
    (fun i => (∑ k, c k * nv A a i k) * g i) ∈ W A a (s + 1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, rfl⟩ := hg
    have : (fun i => (∑ k, c k * nv A a i k) * mono A a S i) =
        ∑ k, c k • mono A a (Sym.cons k S) := by
      funext i
      simp only [mono, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sym.coe_cons,
        Multiset.map_cons, Multiset.prod_cons, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [this]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | zero =>
    have : (fun i => (∑ k, c k * nv A a i k) * (0 : Fin m → ℝ) i) = 0 := by funext i; simp
    rw [this]; exact (W A a (s + 1)).zero_mem
  | add g h _ _ hg hh =>
    have : (fun i => (∑ k, c k * nv A a i k) * (g + h) i) =
        (fun i => (∑ k, c k * nv A a i k) * g i) + fun i => (∑ k, c k * nv A a i k) * h i := by
      funext i; simp [mul_add]
    rw [this]; exact add_mem hg hh
  | smul r g _ hg =>
    have : (fun i => (∑ k, c k * nv A a i k) * (r • g) i) =
        r • fun i => (∑ k, c k * nv A a i k) * g i := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ _ hg

theorem W_mono (hA : ∀ i, #(A i) = a) {s : ℕ} {g : Fin m → ℝ} (hg : g ∈ W A a s) :
    g ∈ W A a (s + 1) := by
  have h := mul_mem (Pi.single (Fin.last a) (1 : ℝ) : Fin (a + 1) → ℝ) hg
  have : (fun i => (∑ k, (Pi.single (Fin.last a) (1 : ℝ) : Fin (a + 1) → ℝ) k * nv A a i k) *
      g i) = g := by
    funext i
    simp [Pi.single_apply, nv_last hA]
  rwa [this] at h

theorem W_le (hA : ∀ i, #(A i) = a) {s b : ℕ} (hsb : s ≤ b) : W A a s ≤ W A a b := by
  induction b with
  | zero => obtain rfl : s = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge s (b + 1) with h | h
    · exact fun g hg => W_mono hA (ih (by omega) hg)
    · obtain rfl : s = b + 1 := by omega
      exact le_rfl

/-- The product of the linear forms `x ↦ ∑ₖ xₖ t_vᵏ` over `v ∈ T` lies in `W #T`. -/
theorem prod_mem (T : Finset ι) :
    (fun i => ∏ v ∈ T, ∑ k : Fin (a + 1), t v ^ (k : ℕ) * nv A a i k) ∈ W A a #T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : (fun i : Fin m => ∏ v ∈ (∅ : Finset ι), ∑ k : Fin (a + 1),
        t v ^ (k : ℕ) * nv A a i k) = mono A a Sym.nil := by
      funext i; simp [mono]
    rw [this, card_empty]
    exact Submodule.subset_span ⟨_, rfl⟩
  | insert v T hv ih =>
    rw [card_insert_of_notMem hv]
    have := mul_mem (fun k => t v ^ (k : ℕ)) ih
    convert this using 2 with i
    rw [prod_insert hv]

/-- The evaluations `fⱼ(nᵢ) = ∏_{v ∈ Bⱼ} Pᵢ(t_v)`. -/
noncomputable def F (B : Fin m → Finset ι) (j : Fin m) : Fin m → ℝ :=
  fun i => ∏ v ∈ B j, (P A i).eval (t v)

theorem F_eq_zero_iff (B : Fin m → Finset ι) (i j : Fin m) :
    F (A := A) B j i = 0 ↔ ¬ Disjoint (A i) (B j) := by
  rw [F, prod_eq_zero_iff, not_disjoint_iff]
  simp only [eval_P_eq_zero_iff]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, h, hv⟩, fun ⟨v, h, hv⟩ => ⟨v, hv, h⟩⟩

theorem linearIndependent (B : Fin m → Finset ι) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i < j → ¬ Disjoint (A i) (B j)) : LinearIndependent ℝ (F (A := A) B) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ n, ∀ j : Fin m, (j : ℕ) = n → c j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [sum_eq_single j] at h
      · exact (mul_eq_zero.mp h).resolve_right fun h' =>
          ((F_eq_zero_iff B j j).mp h') (hdisj j)
      · intro j' _ hj'
        rcases lt_or_gt_of_ne hj' with hlt | hgt
        · rw [ih j' (by rw [← hj]; exact hlt) j' rfl, zero_mul]
        · rw [(F_eq_zero_iff B j j').mpr (hcross j j' hgt), mul_zero]
      · simp
  exact fun j => key j j rfl

omit [Fintype ι] in
/-- **The skew Bollobás theorem** (Lovász, Frankl). -/
theorem card_le_choose [Finite ι] (B : Fin m → Finset ι) {b : ℕ} (hA : ∀ i, #(A i) = a)
    (hB : ∀ i, #(B i) ≤ b) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i < j → ¬ Disjoint (A i) (B j)) : m ≤ (a + b).choose a := by
  classical
  cases nonempty_fintype ι
  have hmem : ∀ j, F (A := A) B j ∈ W A a b := by
    intro j
    have h := prod_mem (A := A) (a := a) (B j)
    have : (fun i => ∏ v ∈ B j, ∑ k : Fin (a + 1), t v ^ (k : ℕ) * nv A a i k) =
        F (A := A) B j := by
      funext i; exact prod_congr rfl fun v _ => sum_nv hA i (t v)
    rw [this] at h
    exact W_le hA (hB j) h
  set V := W A a b
  let F' : Fin m → V := fun j => ⟨F (A := A) B j, hmem j⟩
  have hF' : LinearIndependent ℝ F' :=
    LinearIndependent.of_comp V.subtype (linearIndependent B hdisj hcross)
  have h1 := hF'.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := ℝ) (mono A a (s := b))
  rw [Fintype.card_fin] at h1
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show a + 1 + b - 1 = a + b by omega,
    ← Nat.choose_symm_add] at h2
  exact h1.trans h2

end SkewBollobas
