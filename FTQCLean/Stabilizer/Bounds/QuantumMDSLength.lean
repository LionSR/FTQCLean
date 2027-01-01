/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds.MDSLength
import FTQCLean.Stabilizer.Qudit.FieldPropagation

/-!
# The length of quantum MDS codes

A pure quantum MDS code `[[n, n - 2d + 2, d]]_q` with `d ≥ 3` has length `n ≤ q² + d - 2`
(`Symp.card_le_of_mds`, `FieldStabCode.card_le_of_mds`).

**The stabilizer is classically MDS.** Let `V` be the stabilizer subspace, of dimension `2(d - 1)`,
and suppose every nonzero vector of `V^⊥` has weight at least `d`. Then no nonzero vector of `V`
vanishes on `d - 1` sites (`Symp.eq_zero_of_mds`). Indeed, let `A` be the complement of such a set
`B`. A vector of `V^⊥` supported on `B` has weight below `d`, so it is zero; comparing dimensions,
`V^⊥` and the vectors vanishing on `A` span the whole space. A vector `v ∈ V` supported on `A` is
orthogonal to both, hence to everything, hence zero.

**Counting.** Fix `d - 3` sites `S`; the vectors of `V` vanishing on `S` form a space of dimension
`w ≥ 4`, and for each of the `n - d + 3` sites `i ∉ S` those also vanishing at `i` form a subspace
of dimension at least `w - 2`. Any two of these meet in vectors vanishing on `d - 1` sites, so
only in `0`, and counting nonzero vectors gives `(n - d + 3)(q^{w-2} - 1) ≤ q^w - 1`, that is
`n - d + 3 ≤ q² + 1`.

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over finite
  fields*, IEEE Trans. Inf. Theory 52 (2006), Theorem 63.
* E. M. Rains, *Nonbinary quantum codes*, IEEE Trans. Inf. Theory 45 (1999).
-/

open Finset Module

namespace Symp

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The symplectic vectors vanishing on the sites of `B`. -/
abbrev vanishOn (B : Finset ι) : Submodule K (Symp ι K) := LinearCode.van (B.disjSum B)

omit [Fintype ι] in
theorem mem_vanishOn {B : Finset ι} {v : Symp ι K} :
    v ∈ vanishOn B ↔ ∀ i ∈ B, v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 := by
  simp only [vanishOn, LinearCode.mem_van, Finset.mem_disjSum]
  constructor
  · intro h i hi
    exact ⟨h (Sum.inl i) (Or.inl ⟨i, hi, rfl⟩), h (Sum.inr i) (Or.inr ⟨i, hi, rfl⟩)⟩
  · rintro h _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact (h i hi).1
    · exact (h i hi).2

theorem finrank_vanishOn (B : Finset ι) :
    finrank K (vanishOn (K := K) B) + 2 * #B = 2 * Fintype.card ι := by
  have := LinearCode.finrank_van (K := K) (B.disjSum B)
  rw [card_disjSum, Fintype.card_sum] at this
  change finrank K (LinearCode.van (B.disjSum B)) + 2 * #B = 2 * Fintype.card ι
  omega

variable [DecidableEq K]

/-- **The stabilizer of a pure quantum MDS code is classically MDS**: a vector of `V` vanishing
on `d - 1` sites is zero. -/
theorem eq_zero_of_mds (V : Submodule K (Symp ι K)) {d : ℕ} (hd : 1 ≤ d)
    (hdim : finrank K V = 2 * (d - 1))
    (hpure : ∀ x ∈ dual V, x ≠ 0 → d ≤ weight x) {B : Finset ι} (hB : #B = d - 1)
    {v : Symp ι K} (hv : v ∈ V) (hvB : v ∈ vanishOn B) : v = 0 := by
  classical
  set A := Bᶜ
  have hA : #A + #B = Fintype.card ι := by rw [card_compl]; have := card_le_univ B; omega
  -- dual vectors vanishing on `A` are zero
  have hinf : dual V ⊓ vanishOn A = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxD, hxA⟩ := Submodule.mem_inf.1 hx
    by_contra hx0
    have h1 := hpure x hxD hx0
    have h2 : weight x ≤ #B := by
      refine card_le_card fun i hi => ?_
      by_contra hiB
      have hiA : i ∈ A := mem_compl.2 hiB
      exact (mem_support.1 hi).elim (fun h => h ((mem_vanishOn.1 hxA) i hiA).1)
        (fun h => h ((mem_vanishOn.1 hxA) i hiA).2)
    omega
  have hdual := finrank_add_finrank_dual V
  have hvanA := finrank_vanishOn (K := K) A
  have hsup : dual V ⊔ vanishOn A = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq (dual V) (vanishOn (K := K) A)
    rw [hinf, finrank_bot] at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    omega
  -- `v` is orthogonal to everything
  apply form_nondegenerate.1 v
  intro u
  have hu : u ∈ dual V ⊔ vanishOn A := hsup ▸ Submodule.mem_top
  obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add, (mem_dual.1 ha) v hv, zero_add, form_apply]
  have hterm : ∀ i, v (Sum.inr i) * y (Sum.inl i) = 0 ∧ v (Sum.inl i) * y (Sum.inr i) = 0 := by
    intro i
    by_cases hiB : i ∈ B
    · obtain ⟨h1, h2⟩ := (mem_vanishOn.1 hvB) i hiB
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (mem_vanishOn.1 hy) i (mem_compl.2 hiB)
      simp [h1, h2]
  simp only [dotProduct, Symp.z, Symp.x, LinearMap.funLeft_apply]
  rw [Finset.sum_eq_zero fun i _ => (hterm i).1, Finset.sum_eq_zero fun i _ => (hterm i).2,
    sub_zero]

variable [Fintype K]

/-- **The quantum MDS length bound.** If `V ⊆ Symp ι K` has dimension `2(d - 1)` with `d ≥ 3` and
every nonzero vector of `V^⊥` has weight at least `d`, then `n ≤ q² + d - 2`. -/
theorem card_le_of_mds (V : Submodule K (Symp ι K)) {d : ℕ} (hd : 3 ≤ d)
    (hdim : finrank K V = 2 * (d - 1)) (hpure : ∀ x ∈ dual V, x ≠ 0 → d ≤ weight x) :
    Fintype.card ι ≤ Fintype.card K ^ 2 + d - 2 := by
  have := LinearCode.card_le_of_inf_eq_zero V (fun i => vanishOn {i}) one_le_two (by omega) hdim
    (fun i => by
      have := finrank_vanishOn (K := K) ({i} : Finset ι)
      rw [card_singleton] at this
      rw [finrank_fintype_fun_eq_card, Fintype.card_sum]
      omega) fun S hS x hxV hxS => eq_zero_of_mds V (by omega) hdim hpure hS hxV
    (mem_vanishOn.2 fun i hi => mem_vanishOn.1 (hxS i hi) i (mem_singleton_self i))
  omega

end Symp

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι]

/-- **The quantum MDS length bound for `GF(q)` stabilizer codes.** A pure true
`[[n, k, d]]_q` code with `k + 2d = n + 2` and `d ≥ 3` has `n ≤ q² + d - 2`. -/
theorem card_le_of_mds (S : FieldStabCode p F ι) (hS : S.IsTrue) {d : ℕ} (hd : 3 ≤ d)
    (hmds : S.numLogicalF hS + 2 * d = Fintype.card ι + 2)
    (hpure : ∀ v ∈ Symp.traceDual p S.hat, v ≠ 0 → d ≤ Symp.weight v) :
    Fintype.card ι ≤ Fintype.card F ^ 2 + d - 2 := by
  refine Symp.card_le_of_mds (S.hatF hS) hd ?_ fun x hx hx0 => hpure x ?_ hx0
  · have h1 := (S.isIsotropic_hatF hS).finrank_le
    simp only [numLogicalF, rankF] at hmds
    omega
  · rw [traceDual_hat_of_isTrue S hS]
    exact hx

end FieldStabCode
