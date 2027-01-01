/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds.Singleton
import FTQCLean.Classical.Algebraic.LocallyRecoverable

/-!
# The length of MDS codes

An MDS code `[n, k, n - k + 1]_q` with `k ≥ 2` has length `n ≤ q + k - 1`
(`LinearCode.card_le_of_mds`, Bush's bound). Dually, an MDS code with `2 ≤ n - k` has
`k ≤ q - 1` (`LinearCode.IsMDS.finrank_le`).

**Proof.** Fix `k - 2` coordinates `S`. The codewords vanishing on `S` form a space `W` of dimension
`w ≥ 2`. For each of the `n - k + 2` coordinates `i ∉ S`, the codewords of `W` vanishing at `i` form
a subspace `U_i` of dimension at least `w - 1`. Two of them meet only in `0`, since a codeword
vanishing on `k` coordinates has weight at most `n - k`. Counting nonzero vectors,
`(n - k + 2)(q^{w-1} - 1) ≤ q^w - 1`, which forces `n - k + 2 ≤ q + 1`.

The argument is stated for a space and `n` subspaces of codimension at most `c`
(`LinearCode.card_le_of_inf_eq_zero`), so that it also applies to additive codes over larger
alphabets: `c = 1` here and `c = 2` for symplectic vectors.

## References

* K. A. Bush, *Orthogonal arrays of index unity*, Ann. Math. Statist. 23 (1952).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 11, §5.
-/

open Finset Module

namespace LinearCode

section Counting

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- **Counting nonzero vectors.** Subspaces `U_i ≤ W` with trivial pairwise intersections and
dimensions at least `e` satisfy `#T (q^e - 1) ≤ q^{dim W} - 1`. -/
theorem card_mul_le {ι : Type*} (W : Submodule K V) (T : Finset ι) (U : ι → Submodule K V)
    (hU : ∀ i ∈ T, U i ≤ W) (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → U i ⊓ U j = ⊥) {e : ℕ}
    (he : ∀ i ∈ T, e ≤ finrank K (U i)) :
    #T * (Fintype.card K ^ e - 1) ≤ Fintype.card K ^ finrank K W - 1 := by
  classical
  have := Fintype.ofFinite V
  set q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  have hcard : ∀ P : Submodule K V,
      #(univ.filter fun x : V => x ∈ P ∧ x ≠ 0) = q ^ finrank K P - 1 := by
    intro P
    have h1 : #(univ.filter fun x : V => x ∈ P) = q ^ finrank K P := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have := Module.natCard_eq_pow_finrank (K := K) (V := P)
      rwa [Nat.card_eq_fintype_card (α := K)] at this
    have h2 : (univ.filter fun x : V => x ∈ P ∧ x ≠ 0) =
        (univ.filter fun x : V => x ∈ P).erase 0 := by
      ext x
      simp [and_comm]
    rw [h2, card_erase_of_mem (by simp), h1]
  calc #T * (q ^ e - 1) = ∑ i ∈ T, (q ^ e - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ T, (q ^ finrank K (U i) - 1) := by
        exact sum_le_sum fun i hi => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq (he i hi)) 1
    _ = ∑ i ∈ T, #(univ.filter fun x : V => x ∈ U i ∧ x ≠ 0) := by simp only [hcard]
    _ = #(T.biUnion fun i => univ.filter fun x : V => x ∈ U i ∧ x ≠ 0) := by
        rw [card_biUnion]
        intro i hi j hj hij
        refine Finset.disjoint_left.2 ?_
        intro x hx hx'
        simp only [mem_filter, mem_univ, true_and] at hx hx'
        have : x ∈ U i ⊓ U j := Submodule.mem_inf.2 ⟨hx.1, hx'.1⟩
        rw [hdisj i hi j hj hij, Submodule.mem_bot] at this
        exact hx.2 this
    _ ≤ #(univ.filter fun x : V => x ∈ W ∧ x ≠ 0) := by
        refine card_le_card fun x hx => ?_
        obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hU i hi hx.1, hx.2⟩
    _ = q ^ finrank K W - 1 := hcard W

end Counting

/-- The arithmetic of the counting bound: `m (q^{w-c} - 1) ≤ q^w - 1` with `w ≥ 2c ≥ 2` forces
`m ≤ q^c + 1`. -/
theorem le_of_mul_le {q c w m : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ c) (hw : 2 * c ≤ w)
    (h : m * (q ^ (w - c) - 1) ≤ q ^ w - 1) : m ≤ q ^ c + 1 := by
  set t := q ^ (w - c)
  set Q := q ^ c
  have hQt : q ^ w = Q * t := by rw [← pow_add]; congr 1; omega
  have hQ : 2 ≤ Q := le_trans hq (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hc)
  have htQ : Q ≤ t := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hQt] at h
  by_contra hm
  push Not at hm
  have h1 : 1 ≤ t := by omega
  have h2 : 1 ≤ Q * t := by nlinarith
  have h' : (m : ℤ) * ((t : ℤ) - 1) ≤ (Q : ℤ) * t - 1 := by
    have := (Nat.cast_le (α := ℤ)).2 h
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at this
    exact this
  have hm' : (Q : ℤ) + 2 ≤ m := by exact_mod_cast hm
  have ht' : (Q : ℤ) ≤ t := by exact_mod_cast htQ
  have hQ' : (2 : ℤ) ≤ Q := by exact_mod_cast hQ
  nlinarith

/-- **Bush's bound, abstractly.** Let `C` have dimension `c k` with `k ≥ 2`, and let `P i` be `n`
subspaces of codimension at most `c`. If a vector of `C` that lies in `k` of them is zero, then
`n ≤ q^c + k - 1`. -/
theorem card_le_of_inf_eq_zero {K V ι : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Finite V] [Fintype ι] (C : Submodule K V) (P : ι → Submodule K V) {c k : ℕ}
    (hc : 1 ≤ c) (hk : 2 ≤ k) (hC : finrank K C = c * k)
    (hP : ∀ i, finrank K V ≤ finrank K (P i) + c)
    (h : ∀ S : Finset ι, #S = k → ∀ x ∈ C, (∀ i ∈ S, x ∈ P i) → x = 0) :
    Fintype.card ι ≤ Fintype.card K ^ c + k - 1 := by
  classical
  by_cases hkn : Fintype.card ι < k
  · omega
  have hinf : ∀ (A : Submodule K V) i, finrank K A ≤ finrank K ↥(A ⊓ P i) + c := fun A i => by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (P i)
    have := Submodule.finrank_le (A ⊔ P i)
    have := hP i
    omega
  have hS : ∀ S : Finset ι, c * k ≤ finrank K ↥(C ⊓ S.inf P) + c * #S := fun S => by
    induction S using Finset.induction_on with
    | empty => rw [inf_empty, inf_top_eq, hC]; exact Nat.le_add_right _ _
    | insert i S hi ih =>
      have := hinf (C ⊓ S.inf P) i
      rw [inf_insert, inf_comm (P i), ← inf_assoc, card_insert_of_notMem hi, mul_add, mul_one]
      omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨S, -, hSj⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := j)
    (by rw [card_univ]; omega)
  have hW := hS S
  rw [hSj, mul_add] at hW
  have hcount := card_mul_le (C ⊓ S.inf P) Sᶜ (fun i => C ⊓ S.inf P ⊓ P i)
    (fun _ _ => inf_le_left) (fun i hi l hl hil => (Submodule.eq_bot_iff _).2 fun x hx => ?_)
    (fun i _ => Nat.sub_le_of_le_add (hinf _ i))
  · have := le_of_mul_le Fintype.one_lt_card hc (by omega) hcount
    rw [card_compl, hSj] at this
    omega
  · obtain ⟨⟨⟨hxC, hxS⟩, hxi⟩, -, hxl⟩ := hx
    refine h (insert i (insert l S)) ?_ x hxC ?_
    · rw [card_insert_of_notMem (by simp [hil, mem_compl.1 hi]),
        card_insert_of_notMem (mem_compl.1 hl), hSj]
    · simp only [forall_mem_insert]
      exact ⟨hxi, hxl, Submodule.mem_finsetInf.1 hxS⟩

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι]

/-- **Bush's bound.** A linear code of dimension `k ≥ 2` whose nonzero words have weight at least
`n - k + 1` has length `n ≤ q + k - 1`. -/
theorem card_le_of_mds (C : LinearCode K ι) (hk : 2 ≤ finrank K C)
    (hd : ∀ x ∈ C, x ≠ 0 → Fintype.card ι + 1 - finrank K C ≤ hammingNorm x) :
    Fintype.card ι ≤ Fintype.card K + finrank K C - 1 := by
  have := card_le_of_inf_eq_zero C (fun i => van {i}) le_rfl hk (one_mul _).symm (fun i => by
    have := finrank_van (K := K) ({i} : Finset ι)
    rw [card_singleton] at this
    rw [finrank_fintype_fun_eq_card, this]) fun S hS x hxC hxS => ?_
  · rwa [pow_one] at this
  · by_contra hx0
    have := hammingNorm_le_card_sub fun i hi => mem_van.1 (hxS i hi) i (mem_singleton_self i)
    have := hd x hxC hx0
    have := card_le_univ S
    omega

omit [Fintype K] in
/-- The nonzero words of a linear MDS code have weight at least `n + 1 - k`. -/
theorem IsMDS.le_hammingNorm {C : LinearCode K ι} (hC : IsMDS C) {x : ι → K} (hx : x ∈ C)
    (hx0 : x ≠ 0) : Fintype.card ι + 1 - finrank K C ≤ hammingNorm x := by
  have h1 := minDist_le_hammingNorm C hx hx0
  have h2 : ClassicalCode.minDist (C : Set (ι → K)) = (Fintype.card ι + 1 - finrank K C : ℕ) := by
    have := hC
    rw [IsMDS] at this
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ClassicalCode.minDist (C : Set (ι → K)) = d := by
      refine ⟨(ClassicalCode.minDist (C : Set (ι → K))).toNat, (ENat.natCast_toNat ?_).symm⟩
      intro h
      rw [h, top_add] at this
      exact ENat.top_ne_natCast _ (by exact_mod_cast this)
    rw [hd] at this ⊢
    have : d + finrank K C = Fintype.card ι + 1 := by exact_mod_cast this
    congr 1
    omega
  rw [h2] at h1
  exact_mod_cast h1

/-- **Bush's bound for MDS codes**: `n ≤ q + k - 1` when `k ≥ 2`. -/
theorem IsMDS.card_le {C : LinearCode K ι} (hC : IsMDS C) (hk : 2 ≤ finrank K C) :
    Fintype.card ι ≤ Fintype.card K + finrank K C - 1 :=
  card_le_of_mds C hk fun _ hx hx0 => hC.le_hammingNorm hx hx0

/-- **The dual bound**: an MDS code with `n - k ≥ 2` has dimension `k ≤ q - 1`. -/
theorem IsMDS.finrank_le {C : LinearCode K ι} (hC : IsMDS C)
    (hk : finrank K C + 2 ≤ Fintype.card ι) : finrank K C ≤ Fintype.card K - 1 := by
  have hdual := hC.dual (by omega)
  have hdim := finrank_dual_add_finrank C
  have := hdual.card_le (by omega)
  omega

end LinearCode
