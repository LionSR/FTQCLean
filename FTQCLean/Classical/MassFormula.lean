/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.SelfDualExistence

/-!
# The mass formula for binary self-dual codes

**Theorem** (MacWilliams–Sloane, Ch. 19, Theorem 1 / Pless 1968). The number of binary
self-dual codes of length `2m ≥ 2` is `∏_{i=1}^{m-1} (2^i + 1)`
(`LinearCode.MassFormula.card_selfDual`).

## Proof

Every self-dual code contains the all-ones word `𝟙`. Count sequences `s = (v₁, …, v_r)` such
that `𝟙, v₁, …, v_r` are linearly independent and span a self-orthogonal code `D(s)` inside a
fixed code `U` (`LinearCode.MassFormula.Good`). Given such an `s` of length `j`, the words that
extend it are those of `(U ∩ D(s)^⊥) \ D(s)`: a word orthogonal to `𝟙` is orthogonal to
itself, since `v · v = v · 𝟙` over `𝔽₂` (`LinearCode.MassFormula.good_snoc_iff`). So

* in the whole space there are `∏_{j<r} (2^{2m-j-1} - 2^{j+1})` such sequences
  (`LinearCode.MassFormula.card_good_top`);
* inside a self-dual code `C` there are `∏_{j<r} (2^m - 2^{j+1})`
  (`LinearCode.MassFormula.card_good_selfDual`).

For `r = m - 1` the span of a sequence of the first kind is a self-dual code, and the sequences
of the first kind are partitioned by their spans into sequences of the second kind. The
quotient of the two products is `∏_{j < m-1} (2^{m-1-j} + 1)`, factor by factor.

## References

* V. Pless, *On the uniqueness of the Golay codes*, J. Combin. Theory 5 (1968).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 19, §2.
-/

open Finset Module

namespace LinearCode.MassFormula

variable {ι : Type*} [Fintype ι]

/-- The span of the all-ones word and the words of `s`. -/
def span1 {j : ℕ} (s : Fin j → ι → ZMod 2) : LinearCode (ZMod 2) ι :=
  Submodule.span (ZMod 2) (Set.range (Fin.cons 1 s : Fin (j + 1) → ι → ZMod 2))

/-- `𝟙, s₁, …, s_j` are linearly independent and span a self-orthogonal subcode of `U`. -/
def Good (U : LinearCode (ZMod 2) ι) {j : ℕ} (s : Fin j → ι → ZMod 2) : Prop :=
  LinearIndependent (ZMod 2) (Fin.cons 1 s : Fin (j + 1) → ι → ZMod 2) ∧ span1 s ≤ U ∧
    span1 s ≤ (span1 s).dual

theorem mem_dual_span {S : Set (ι → ZMod 2)} {y : ι → ZMod 2} :
    y ∈ dual (Submodule.span (ZMod 2) S) ↔ ∀ x ∈ S, x ⬝ᵥ y = 0 := by
  constructor
  · intro h x hx
    exact mem_dual.1 h x (Submodule.subset_span hx)
  · intro h
    rw [mem_dual]
    intro x hx
    exact Submodule.span_induction (p := fun x _ => x ⬝ᵥ y = 0) (fun w hw => h w hw) (by simp)
      (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_dotProduct, hb, smul_zero]) hx

theorem span_le_dual_iff {S : Set (ι → ZMod 2)} :
    Submodule.span (ZMod 2) S ≤ dual (Submodule.span (ZMod 2) S) ↔
      ∀ x ∈ S, ∀ y ∈ S, x ⬝ᵥ y = 0 := by
  rw [Submodule.span_le]
  exact ⟨fun h x hx y hy => mem_dual_span.1 (h hy) x hx,
    fun h y hy => mem_dual_span.2 fun x hx => h x hx y hy⟩

/-- Over `𝔽₂`, `v · v = v · 𝟙`. -/
theorem dotProduct_self (v : ι → ZMod 2) : v ⬝ᵥ v = v ⬝ᵥ 1 := by
  simp only [dotProduct, Pi.one_apply, mul_one]
  refine sum_congr rfl fun i _ => ?_
  generalize v i = a
  revert a
  decide

theorem one_dotProduct_one (hn : Even (Fintype.card ι)) : (1 : ι → ZMod 2) ⬝ᵥ 1 = 0 := by
  simp only [dotProduct, Pi.one_apply, mul_one, sum_const, card_univ, nsmul_eq_mul]
  exact (ZMod.natCast_eq_zero_iff_even).2 hn

/-- **The extension step.** -/
theorem good_snoc_iff (U : LinearCode (ZMod 2) ι) {j : ℕ} (s : Fin j → ι → ZMod 2)
    (v : ι → ZMod 2) :
    Good U (Fin.snoc s v) ↔ Good U s ∧ (v ∈ U ∧ v ∈ (span1 s).dual ∧ v ∉ span1 s) := by
  have h1 : (1 : ι → ZMod 2) ∈ Set.range (Fin.cons 1 s : Fin (j + 1) → ι → ZMod 2) := ⟨0, rfl⟩
  unfold Good span1
  rw [Fin.cons_snoc_eq_snoc_cons, linearIndependent_finSnoc, Fin.range_snoc, Submodule.span_le,
    Set.insert_subset_iff, ← Submodule.span_le, span_le_dual_iff, span_le_dual_iff,
    mem_dual_span]
  set R := Set.range (Fin.cons 1 s : Fin (j + 1) → ι → ZMod 2)
  simp only [Set.mem_insert_iff, forall_eq_or_imp]
  constructor
  · rintro ⟨⟨hli, hv⟩, ⟨hvU, hRU⟩, ⟨-, hvR⟩, hR⟩
    exact ⟨⟨hli, hRU, fun x hx y hy => (hR x hx).2 y hy⟩, hvU, fun x hx => (hR x hx).1, hv⟩
  · rintro ⟨⟨hli, hRU, hR⟩, hvU, hRv, hv⟩
    refine ⟨⟨hli, hv⟩, ⟨hvU, hRU⟩, ⟨?_, fun y hy => ?_⟩, fun x hx => ⟨hRv x hx, hR x hx⟩⟩
    · rw [dotProduct_self, dotProduct_comm]
      exact hRv 1 h1
    · rw [dotProduct_comm]
      exact hRv y hy

/-! ### Counting -/

/-- The base sequence (only `𝟙`) is good in a code containing `𝟙`, for even lengths. -/
theorem good_zero (U : LinearCode (ZMod 2) ι) (hU : (1 : ι → ZMod 2) ∈ U)
    (hn : Even (Fintype.card ι)) [Nonempty ι] (s : Fin 0 → ι → ZMod 2) : Good U s := by
  have hr : Set.range (Fin.cons 1 s : Fin 1 → ι → ZMod 2) = {1} := by
    rw [Fin.range_cons, Set.range_eq_empty, insert_empty_eq]
  refine ⟨linearIndependent_finCons.2 ⟨linearIndependent_empty_type, ?_⟩, ?_, ?_⟩
  · rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
    intro h
    have := congrFun h (Classical.arbitrary ι)
    simp at this
  · rw [span1, hr, Submodule.span_le, Set.singleton_subset_iff]
    exact hU
  · rw [span1, hr, span_le_dual_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact one_dotProduct_one hn

open scoped Classical in
theorem card_good_zero (U : LinearCode (ZMod 2) ι) (hU : (1 : ι → ZMod 2) ∈ U)
    (hn : Even (Fintype.card ι)) [Nonempty ι] :
    #(univ.filter fun s : Fin 0 → ι → ZMod 2 => Good U s) = 1 := by
  rw [filter_true_of_mem fun s _ => good_zero U hU hn s, card_univ, Fintype.card_unique]

open scoped Classical in
/-- **Counting by extension.** If the sequences of length `j + 1` satisfying `P` are the
extensions `snoc s v` of sequences satisfying `Q` by `v ∈ A s`, and each `A s` has `f`
elements, then `#P = #Q · f`. -/
theorem card_succ_of_snoc {j : ℕ} (P : (Fin (j + 1) → ι → ZMod 2) → Prop)
    (Q : (Fin j → ι → ZMod 2) → Prop) (A : (Fin j → ι → ZMod 2) → (ι → ZMod 2) → Prop)
    (hP : ∀ s v, P (Fin.snoc s v) ↔ Q s ∧ A s v) (f : ℕ)
    (hf : ∀ s, Q s → #(univ.filter (A s)) = f) :
    #(univ.filter P) = #(univ.filter Q) * f := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Fin.init) (t := univ.filter Q)]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_filter] at hs
    rw [← hf s hs.2]
    refine card_nbij' (fun t => t (Fin.last j)) (fun v => Fin.snoc s v) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      have := ht.1
      rw [← Fin.snoc_init_self t, ht.2, hP] at this
      exact this.2
    · intro v hv
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨(hP s v).2 ⟨hs.2, hv⟩, by simp⟩
    · intro t ht
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
      change Fin.snoc s (t (Fin.last j)) = t
      rw [← ht.2]
      exact Fin.snoc_init_self t
    · intro v _
      simp
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    rw [← Fin.snoc_init_self t, hP] at ht
    exact ht.1

open scoped Classical in
theorem card_good_succ (U : LinearCode (ZMod 2) ι) {j : ℕ} (f : ℕ)
    (hf : ∀ s : Fin j → ι → ZMod 2, Good U s →
      #(univ.filter fun v => v ∈ U ∧ v ∈ (span1 s).dual ∧ v ∉ span1 s) = f) :
    #(univ.filter fun t : Fin (j + 1) → ι → ZMod 2 => Good U t) =
      #(univ.filter fun s : Fin j → ι → ZMod 2 => Good U s) * f := by
  convert card_succ_of_snoc _ _ _ (good_snoc_iff U) f fun s hs => by convert hf s hs

open scoped Classical in
theorem card_mem (W : LinearCode (ZMod 2) ι) :
    #(univ.filter (· ∈ W)) = 2 ^ finrank (ZMod 2) W := by
  classical
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [ZMod.card] at this
  rw [← this, Fintype.card_subtype]

theorem finrank_span1 {U : LinearCode (ZMod 2) ι} {j : ℕ} {s : Fin j → ι → ZMod 2}
    (hs : Good U s) : finrank (ZMod 2) (span1 s) = j + 1 := by
  rw [span1, finrank_span_eq_card hs.1, Fintype.card_fin]

open scoped Classical in
/-- The number of extensions of a good sequence, when `U ∩ D(s)^⊥ = W ⊇ D(s)`. -/
theorem card_ext {U W : LinearCode (ZMod 2) ι} {j : ℕ} {s : Fin j → ι → ZMod 2}
    (hs : Good U s) (hW : ∀ v, v ∈ U ∧ v ∈ (span1 s).dual ↔ v ∈ W) (hDW : span1 s ≤ W) :
    #(univ.filter fun v => v ∈ U ∧ v ∈ (span1 s).dual ∧ v ∉ span1 s) =
      2 ^ finrank (ZMod 2) W - 2 ^ (j + 1) := by
  classical
  have : (univ.filter fun v => v ∈ U ∧ v ∈ (span1 s).dual ∧ v ∉ span1 s) =
      univ.filter (· ∈ W) \ univ.filter (· ∈ span1 s) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, ← hW]
    tauto
  rw [this, card_sdiff_of_subset, card_mem, card_mem, finrank_span1 hs]
  intro v
  simp only [mem_filter, mem_univ, true_and]
  exact fun h => hDW h

variable [Nonempty ι] {m : ℕ}

open scoped Classical in
/-- **Sequences in the whole space.** -/
theorem card_good_top (hn : Fintype.card ι = 2 * m) (r : ℕ) :
    #(univ.filter fun s : Fin r → ι → ZMod 2 => Good ⊤ s) =
      ∏ j ∈ range r, (2 ^ (2 * m - (j + 1)) - 2 ^ (j + 1)) := by
  induction r with
  | zero => exact card_good_zero ⊤ Submodule.mem_top ⟨m, by omega⟩
  | succ r ih =>
    rw [card_good_succ ⊤ _ fun s hs => ?_, ih, prod_range_succ]
    rw [card_ext (W := (span1 s).dual) hs (fun v => by simp) hs.2.2]
    congr 2
    have := finrank_dual_add_finrank (span1 s)
    rw [finrank_span1 hs, hn] at this
    omega

omit [Nonempty ι] in
theorem one_mem_of_isSelfDual {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) :
    (1 : ι → ZMod 2) ∈ C := by
  rw [← hC, mem_dual]
  intro x hx
  rw [← dotProduct_self]
  rw [← hC] at hx
  exact mem_dual.1 hx x (hC.symm ▸ hx)

omit [Nonempty ι] in
theorem finrank_of_isSelfDual (hn : Fintype.card ι = 2 * m) {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) : finrank (ZMod 2) C = m := by
  have := finrank_dual_add_finrank C
  rw [hC, hn] at this
  omega

open scoped Classical in
/-- **Sequences inside a self-dual code.** -/
theorem card_good_selfDual (hn : Fintype.card ι = 2 * m) {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (r : ℕ) :
    #(univ.filter fun s : Fin r → ι → ZMod 2 => Good C s) =
      ∏ j ∈ range r, (2 ^ m - 2 ^ (j + 1)) := by
  induction r with
  | zero => exact card_good_zero C (one_mem_of_isSelfDual hC) ⟨m, by omega⟩
  | succ r ih =>
    rw [card_good_succ C _ fun s hs => ?_, ih, prod_range_succ]
    have hle : C ≤ (span1 s).dual := by
      have := dual_anti hs.2.1
      rwa [hC] at this
    rw [card_ext (W := C) hs (fun v => ⟨fun h => h.1, fun h => ⟨h, hle h⟩⟩) hs.2.1,
      finrank_of_isSelfDual hn hC]

theorem factor_eq {j : ℕ} (hj : j + 1 < m) :
    (2 ^ m - 2 ^ (j + 1)) * (2 ^ (m - 1 - j) + 1) = 2 ^ (2 * m - (j + 1)) - 2 ^ (j + 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, m = j + 1 + b := ⟨m - (j + 1), by omega⟩
  have e1 : j + 1 + b - 1 - j = b := by omega
  have e2 : 2 * (j + 1 + b) - (j + 1) = j + 1 + 2 * b := by omega
  rw [e1, e2]
  have h1 : 2 ^ (j + 1) ≤ 2 ^ (j + 1 + b) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ (j + 1) ≤ 2 ^ (j + 1 + 2 * b) := Nat.pow_le_pow_right two_pos (by omega)
  zify [h1, h2]
  ring

/-- **The mass formula.** The number of binary self-dual codes of length `2m ≥ 2` is
`∏_{i=1}^{m-1} (2^i + 1)`. -/
theorem card_selfDual (hn : Fintype.card ι = 2 * m) :
    Nat.card {C : LinearCode (ZMod 2) ι // C.IsSelfDual} =
      ∏ i ∈ range (m - 1), (2 ^ (i + 1) + 1) := by
  classical
  have hm : 1 ≤ m := by
    have := Fintype.card_pos (α := ι)
    omega
  have : Finite (LinearCode (ZMod 2) ι) :=
    Finite.of_injective (fun C : LinearCode (ZMod 2) ι => (C : Set (ι → ZMod 2)))
      SetLike.coe_injective
  let := Fintype.ofFinite {C : LinearCode (ZMod 2) ι // C.IsSelfDual}
  rw [Nat.card_eq_fintype_card]
  have hsum : #(univ.filter fun s : Fin (m - 1) → ι → ZMod 2 => Good ⊤ s) =
      ∑ C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual},
        #(univ.filter fun s : Fin (m - 1) → ι → ZMod 2 => Good C.val s) := by
    rw [← card_sigma]
    symm
    have hspan : ∀ s : Fin (m - 1) → ι → ZMod 2, Good ⊤ s → (span1 s).IsSelfDual := by
      intro s hs
      refine isSelfDual_of_le_dual hs.2.2 ?_
      rw [finrank_span1 hs, hn]
      omega
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨C, s⟩ hp
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
      exact ⟨hp.1, le_top, hp.2.2⟩
    · rintro ⟨C, s⟩ hp ⟨C', s'⟩ hp' (h : s = s')
      subst h
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp hp'
      have key : ∀ D : {C : LinearCode (ZMod 2) ι // C.IsSelfDual}, Good D.val s →
          span1 s = D.val :=
        fun D hD => Submodule.eq_of_le_of_finrank_eq hD.2.1 (by
          rw [finrank_span1 hD, finrank_of_isSelfDual hn D.property]
          omega)
      have : C = C' := Subtype.ext ((key C hp).symm.trans (key C' hp'))
      subst this
      rfl
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      exact ⟨⟨⟨span1 s, hspan s hs⟩, s⟩, by
        simp only [mem_sigma, mem_univ, mem_filter, true_and]
        exact ⟨hs.1, le_rfl, hs.2.2⟩, rfl⟩
  rw [sum_congr rfl fun C _ => card_good_selfDual hn C.property (m - 1), sum_const, card_univ,
    smul_eq_mul, card_good_top hn] at hsum
  have hfac : ∏ j ∈ range (m - 1), (2 ^ (2 * m - (j + 1)) - 2 ^ (j + 1)) =
      (∏ j ∈ range (m - 1), (2 ^ m - 2 ^ (j + 1))) *
        ∏ j ∈ range (m - 1), (2 ^ (m - 1 - j) + 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => (factor_eq ?_).symm
    rw [mem_range] at hj
    omega
  have hpos : 0 < ∏ j ∈ range (m - 1), (2 ^ m - 2 ^ (j + 1)) := by
    refine prod_pos fun j hj => ?_
    rw [mem_range] at hj
    have : 2 ^ (j + 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  rw [hfac, mul_comm] at hsum
  have := Nat.eq_of_mul_eq_mul_right hpos hsum
  rw [← this, ← prod_range_reflect (fun i => 2 ^ (i + 1) + 1) (m - 1)]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 2
  omega

/-- Length `8`: there are `135` binary self-dual codes. -/
theorem card_selfDual_eight :
    Nat.card {C : LinearCode (ZMod 2) (Fin 8) // C.IsSelfDual} = 135 := by
  rw [card_selfDual (m := 4) (by simp)]
  decide

end LinearCode.MassFormula
