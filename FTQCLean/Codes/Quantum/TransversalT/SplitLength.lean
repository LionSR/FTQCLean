/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Hilbert
import FTQCLean.Codes.Quantum.TransversalT.SplitEnumerators
import FTQCLean.Codes.Quantum.TransversalT.SplitLP32
import FTQCLean.Codes.Quantum.TransversalT.SplitLP49

/-!
# Codes with transversal `T`: distance 5 needs 33 qubits, distance 7 needs 50

**Theorem** (`thirtyThree_le_card`, `fifty_le_card`). A CSS code with transversal `T` acting as
a non-Clifford gate (`IsTransversalTCode`) with X and Z distances at least 5 has `n ≥ 33`; with
distances at least 7, `n ≥ 50`. The Hilbert-space forms are `thirtyThree_le_card_of_transversalT`
and `fifty_le_card_of_transversalT`, with the hypotheses of `Hilbert.lean`.

These improve `twentyNine_le_card` and `thirtyNine_le_card` (`Length.lean`), which use the weight
enumerators of `D` and `x + D` only. Here the coordinates are split by the support of a lightest
logical X operator (`exists_splitData`), and the split linear program (`SplitLP.lean`) is
infeasible at length 32 for distance 5 (`SplitLP32.lean`) and at length 49 for distance 7
(`SplitLP49.lean`).

The smallest known codes have `n = 49` at distance 5 (the computer classification of
arXiv:2609.30860 finds no generalised triorthogonal code of length below 49 with distance 5, up to
length 54; not a proof in Lean) and more at distance 7. Not covered: non-CSS codes, more general
transversal gates, and the gap `33 ≤ n ≤ 49` at distance 5.
-/

open Finset

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of `a ∈ D` with `wt_W a = u` and `wt_{W^c} a = v`. -/
noncomputable def splitA (D : LinearCode (ZMod 2) ι) (W : Finset ι) (u v : ℕ) : ℕ :=
  #((LinearCode.words D).filter fun a => wtIn W a = u ∧ wtOut W a = v)

theorem wtIn_le (W : Finset ι) (a : ι → ZMod 2) : wtIn W a ≤ #W := by
  rw [wtIn, ← hammingNorm_finset, ← card_subtype_mem]
  exact hammingNorm_le_card_fintype

theorem wtOut_le (W : Finset ι) (a : ι → ZMod 2) : wtOut W a ≤ Fintype.card ι - #W := by
  rw [wtOut, ← hammingNorm_subtype, ← Fintype.card_coe W, ← Fintype.card_subtype_compl]
  exact hammingNorm_le_card_fintype

theorem sum_splitA (D : LinearCode (ZMod 2) ι) (W : Finset ι) (f : ℕ → ℕ → ℝ) :
    ∑ u ∈ range (#W + 1), ∑ v ∈ range (Fintype.card ι - #W + 1), f u v * splitA D W u v =
      ∑ a ∈ LinearCode.words D, f (wtIn W a) (wtOut W a) := by
  rw [← sum_product (f := fun p : ℕ × ℕ => f p.1 p.2 * splitA D W p.1 p.2)]
  rw [← sum_fiberwise_of_maps_to (s := LinearCode.words D)
    (t := range (#W + 1) ×ˢ range (Fintype.card ι - #W + 1)) (g := fun a => (wtIn W a, wtOut W a))
    (fun a _ => mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (wtIn_le W a)),
      mem_range.2 (Nat.lt_succ_of_le (wtOut_le W a))⟩)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_congr rfl (g := fun _ => f p.1 p.2) fun a ha => by rw [← (mem_filter.1 ha).2],
    sum_const, nsmul_eq_mul, mul_comm, splitA]
  congr 3

theorem wtIn_eq (W : Finset ι) (a : ι → ZMod 2) : wtIn W a = #(W.filter fun i => a i ≠ 0) := by
  rw [wtIn]
  congr 1
  ext i
  simp

/-- If `y` is one exactly on `W`, then `wt (y + a) + wt_W a = #W + wt_{W^c} a`. -/
theorem hammingNorm_add_eq {W : Finset ι} {y : ι → ZMod 2} (hy : ∀ i, y i ≠ 0 ↔ i ∈ W)
    (a : ι → ZMod 2) : hammingNorm (y + a) + wtIn W a = #W + wtOut W a := by
  have hy1 : ∀ i ∈ W, y i = 1 := fun i hi => F2.eq_one_of_ne_zero ((hy i).2 hi)
  have hy0 : ∀ i ∉ W, y i = 0 := fun i hi => by
    by_contra h
    exact hi ((hy i).1 h)
  have h1 : wtOut W (y + a) = wtOut W a := by
    unfold wtOut
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨hi, by simpa [hy0 i hi] using h⟩
    · rintro ⟨hi, h⟩
      exact ⟨hi, by simpa [hy0 i hi] using h⟩
  have h2 : wtIn W (y + a) + wtIn W a = #W := by
    rw [wtIn_eq, wtIn_eq, add_comm, ← card_filter_add_card_filter_not (s := W)
      (fun i => a i ≠ 0)]
    congr 2
    ext i
    simp only [mem_filter, Pi.add_apply, not_not]
    constructor
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      rw [hy1 i hi] at h
      revert h
      generalize a i = t
      revert t
      decide
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      rw [hy1 i hi, h]
      decide
  rw [← wtIn_add_wtOut W (y + a), h1]
  omega

variable {D : LinearCode (ZMod 2) ι} {x : ι → ZMod 2} {r d : ℕ}

omit [DecidableEq ι] in
/-- **The split linear program of a code with transversal `T`.** Take a logical X operator `y`
of least weight `w` in its coset and split the coordinates into its support `W` and the rest. -/
theorem exists_splitData' (h : IsTransversalTCode D x r d) :
    ∃ w, w % 2 = 1 ∧ d ≤ w ∧ w ≤ Fintype.card ι ∧ ∃ L : SplitData w (Fintype.card ι - w) d,
      ((∀ u ∈ D.dual, x ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u) →
        ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) := by
  classical
  obtain ⟨a0, ha0, hmin⟩ := exists_min_image (LinearCode.words D)
    (fun a => hammingNorm (x + a)) ⟨0, LinearCode.mem_words.2 D.zero_mem⟩
  rw [LinearCode.mem_words] at ha0
  set y := x + a0 with hy_def
  set W : Finset ι := univ.filter fun i => y i ≠ 0 with hW_def
  have hy : ∀ i, y i ≠ 0 ↔ i ∈ W := by simp [W]
  have hW : #W = hammingNorm y := rfl
  have hwr : hammingNorm y % 8 = r := h.weight_coset a0 ha0
  have hdw : d ≤ hammingNorm y := h.xDist a0 ha0
  have hcos : ∀ a ∈ D, hammingNorm (y + a) % 8 = r := fun a ha => by
    rw [hy_def, add_assoc]
    exact h.weight_coset _ (D.add_mem ha0 ha)
  have hmin' : ∀ a ∈ D, hammingNorm y ≤ hammingNorm (y + a) := fun a ha => by
    have := hmin (a0 + a) (LinearCode.mem_words.2 (D.add_mem ha0 ha))
    rwa [← add_assoc] at this
  have hself : ∀ a ∈ D, a ∈ D.dual := fun a ha => LinearCode.mem_dual.2 fun b hb =>
    dotProduct_eq_zero_of_mod_eight (h.weight_D b hb) (h.weight_D a ha)
      (h.weight_D _ (D.add_mem hb ha))
  have hyb : ∀ b : ι → ZMod 2, y ⬝ᵥ b = (wtIn W b : ZMod 2) := fun b => by
    rw [dotProduct_eq_card, wtIn]
    congr 2
    ext i
    simp only [mem_filter, mem_univ, true_and, ← hy]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; exact one_ne_zero, by rw [h2]; exact one_ne_zero⟩
    · rintro ⟨h1, h2⟩
      exact ⟨F2.eq_one_of_ne_zero h1, F2.eq_one_of_ne_zero h2⟩
  refine ⟨#W, by rw [hW]; have := h.odd; omega, hW ▸ hdw, card_le_univ _, {
    A := fun u v => splitA D W u v
    E := fun s t => #(LinearCode.words D) *
      #((LinearCode.words D.dual).filter fun b => wtIn W b = s ∧ wtOut W b = t)
    S := #(LinearCode.words D)
    A_nonneg := fun _ _ => Nat.cast_nonneg _
    A_zero := by
      have : (LinearCode.words D).filter (fun a => wtIn W a = 0 ∧ wtOut W a = 0) = {0} := by
        ext a
        simp only [mem_filter, LinearCode.mem_words, mem_singleton]
        constructor
        · rintro ⟨-, h1, h2⟩
          have := wtIn_add_wtOut W a
          rw [h1, h2] at this
          exact hammingNorm_eq_zero.1 this.symm
        · rintro rfl
          refine ⟨D.zero_mem, ?_, ?_⟩ <;> simp [wtIn, wtOut]
      simp only [splitA, this, card_singleton, Nat.cast_one]
    A_eq_zero := fun u v huv => by
      simp only [splitA, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, LinearCode.mem_words]
      rintro a ha ⟨rfl, rfl⟩
      apply huv
      rw [SplitData.mem_splitSupp]
      have h1 := wtIn_add_wtOut W a
      have h2 := hammingNorm_add_eq hy a
      have h3 := hcos a ha
      have h4 := hmin' a ha
      have h5 := h.weight_D a ha
      refine ⟨wtIn_le W a, wtOut_le W a, ?_, ?_, ?_⟩ <;> omega
    sum_A := by
      have := sum_splitA D W (fun _ _ => 1)
      simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at this
      exact this
    e := fun s t => by
      rw [sum_splitA D W (fun u v => (krawtchouk 1 #W s u * krawtchouk 1 (Fintype.card ι - #W) t v
        : ℝ))]
      exact_mod_cast sum_split_krawtchouk D W s t
    E_nonneg := fun _ _ => by positivity
    E_ge := fun s t => by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
      simp only [mem_filter, LinearCode.mem_words] at ha ⊢
      exact ⟨hself a ha.1, ha.2⟩
    E_eq_zero := fun s t hs hst => by
      rw [mul_eq_zero]
      right
      simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, LinearCode.mem_words]
      rintro b hb ⟨rfl, rfl⟩
      have hxb : x ⬝ᵥ b ≠ 0 := by
        have e1 := hyb b
        rw [hy_def, add_dotProduct, LinearCode.mem_dual.1 hb a0 ha0, add_zero] at e1
        rw [e1, Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd, Nat.odd_iff]
        exact hs
      have := h.zDist b hb hxb
      rw [← wtIn_add_wtOut W b] at this
      omega
    S_pow := ⟨Module.finrank (ZMod 2) D, by rw [LinearCode.card_words]; push_cast; rfl⟩ },
    fun hZS s t hs h1 h2 => ?_⟩
  change (#(LinearCode.words D) : ℝ) *
    #((LinearCode.words D.dual).filter fun b => wtIn W b = s ∧ wtOut W b = t) = 0
  rw [mul_eq_zero]
  right
  simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, LinearCode.mem_words]
  rintro b hb ⟨rfl, rfl⟩
  have hxb : x ⬝ᵥ b = 0 := by
    have e1 := hyb b
    rw [hy_def, add_dotProduct, LinearCode.mem_dual.1 hb a0 ha0, add_zero] at e1
    rw [e1, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
    exact hs
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [wtIn, wtOut] at h1
  have := hZS b hb hxb hb0
  rw [← wtIn_add_wtOut W b] at this
  omega

omit [DecidableEq ι] in
theorem exists_splitData (h : IsTransversalTCode D x r d) :
    ∃ w, w % 2 = 1 ∧ d ≤ w ∧ w ≤ Fintype.card ι ∧
      Nonempty (SplitData w (Fintype.card ι - w) d) := by
  obtain ⟨w, h1, h2, h3, L, -⟩ := exists_splitData' h
  exact ⟨w, h1, h2, h3, ⟨L⟩⟩

omit [DecidableEq ι] in
/-- **A CSS code with transversal `T` and distance 5 has at least 33 qubits.** -/
theorem thirtyThree_le_card (h : IsTransversalTCode D x r d) (hd : 5 ≤ d) :
    33 ≤ Fintype.card ι := by
  classical
  by_contra hn
  obtain ⟨w, hw, hdw, hwn, ⟨L⟩⟩ := exists_splitData h
  exact false_of_splitData_32_5 hw (by omega) (show w + (32 - w) = 32 by omega)
    ((L.ofLE hd).lift (32 - w) (by omega))

omit [DecidableEq ι] in
/-- **A CSS code with transversal `T` and distance 7 has at least 50 qubits.** -/
theorem fifty_le_card (h : IsTransversalTCode D x r d) (hd : 7 ≤ d) :
    50 ≤ Fintype.card ι := by
  classical
  by_contra hn
  obtain ⟨w, hw, hdw, hwn, ⟨L⟩⟩ := exists_splitData h
  exact false_of_splitData_49_7 hw (by omega) (show w + (49 - w) = 49 by omega)
    ((L.ofLE hd).lift (49 - w) (by omega))

/-- **Distance 5: at least 33 qubits**, for a CSS code on whose code space transversal `T` acts
as a non-Clifford gate (the hypotheses of `fifteen_le_card_of_transversalT`). -/
theorem thirtyThree_le_card_of_transversalT {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    (hX : C.XDistGE 5) (hZ : C.ZDistGE 5) : 33 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_of_transversalT hT hNC hX hZ
  exact thirtyThree_le_card h le_rfl

/-- **Distance 7: at least 50 qubits**, for a CSS code on whose code space transversal `T` acts
as a non-Clifford gate. -/
theorem fifty_le_card_of_transversalT {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    (hX : C.XDistGE 7) (hZ : C.ZDistGE 7) : 50 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_of_transversalT hT hNC hX hZ
  exact fifty_le_card h le_rfl

end TransversalT
