/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Shannon.Viterbi
import FTQCLean.Stabilizer.Convolutional

/-!
# Decoding quantum convolutional codes: the quantum Viterbi algorithm, catastrophic decoders,
and the distance of the examples

This file continues `FTQCLean.Stabilizer.Convolutional` with the parts of Gottesman's
Section 9.2 that concern errors.

**The quantum Viterbi algorithm** (Algorithm 9.2). For a shift-invariant stabilizer
convolutional code whose generators `M_j(D)` reach over `m + 1` consecutive blocks, the
syndrome of the terminated code on `W` blocks is a family of bits indexed by the shifted
generators `D^k M_j` lying in the window. Each of them is a sum over the blocks of the error
that only involves `m + 1` consecutive blocks, so the search for a lowest-weight error with the
measured syndrome is a trellis problem (`FTQCLean.Classical.Shannon.Viterbi`) whose symbols are the
Pauli errors on one block and whose states are the errors on the last `m` blocks — the book's
table of `4^(w - r)` Paulis. The generic correctness theorem then says that the quantum Viterbi
decoder returns a lowest-weight Pauli error with the measured syndrome.

**Catastrophic decoders** (Definition 9.4). A decoder assigns to each syndrome of each
terminated code a correction; for an error `Q` the correction composed with `Q` is a logical
operator `R_Q`, and the decoder is catastrophic if some finite-weight `Q` has `R_Q` of unbounded
weight as the code grows. We prove that `R_Q` is a logical operator and that every decoder
returning lowest-weight corrections — the quantum Viterbi decoder in particular — has
`wt R_Q ≤ 2 wt Q`, so it is not catastrophic. Consequently, **as literally stated,
Definition 9.4 makes no stabilizer convolutional code catastrophic** (every code has a
non-catastrophic decoder); the notion is meaningful for decoders.

**Distance 3 of Tables 9.2 and 9.3.** For the infinite codes (the limit of the terminated
codes) we prove that every Pauli of weight at most `2` commuting with all shifts of all
generators is the identity, and exhibit logical operators of weight `3` outside the
stabilizer: both codes have distance exactly `3`. The finitely many local cases are checked by
`decide`.

**The terminators `M₀`, `M₀'`.** The extra generators produced by the initial unitary `W`
commute with all generators and logical operators of the semi-infinite code (all shifts
`D^k`, `k ≥ 0`), but not with the shifts reaching before the start of the code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2, Tables 9.2 and 9.3 (p. 148), Algorithm 9.2 (pp. 150–151), Definition 9.4
(p. 152).

## Main definitions

* `QConvCode.syndrome`: the syndrome of a Pauli on the terminated code.
* `QConvCode.syndTrellis`, `QConvCode.viterbiDecode`: the quantum Viterbi decoder.
* `QConvCode.syndTrellisCost`, `QConvCode.viterbiDecodeCost`: the decoder for an arbitrary cost of
  each block error; `QConvCode.blockCost` is the total cost of a Pauli on the terminated code.
* `QConvCode.Decoder`, `QConvCode.residual`, `QConvCode.Decoder.IsCatastrophic`,
  `QConvCode.IsCatastrophic`: Definition 9.4.
* `Convolutional.qwt`: the number of qubits on which a Pauli of the infinite chain acts.
* `QConvCode.DistGE`: distance at least `d` of the infinite code.
* `Table92.M0`, `Table93.M0`, `Table93.M0'`: the terminators.
* `Table92.terminated`: the terminated code of Table 9.2 with the terminator `M₀`.

## Main statements

* `QConvCode.viterbiDecodeCost_spec`, `QConvCode.viterbiDecode_spec`: **correctness of the quantum
  Viterbi algorithm**, for arbitrary costs and for the weight.
* `QConvCode.syndrome_residual`: `R_Q` is a logical operator.
* `QConvCode.weight_residual_le`, `QConvCode.not_isCatastrophic_of_minWeight`: lowest-weight
  decoders are not catastrophic; `QConvCode.viterbiDecoder_not_isCatastrophic`.
* `QConvCode.not_isCatastrophic`: no code is catastrophic in the sense of Definition 9.4.
* `QConvCode.eq_zero_of_isLogical_of_qwt_le_two`: a criterion for detecting all errors of
  weight at most `2`, checked block by block.
* `Table92.distance_eq_three`, `Table93.distance_eq_three`: both codes have distance `3`.
* `Table92.pairing_M0`, `Table93.pairing_M0`: the terminators commute with the semi-infinite
  code (all shifts `D^k`, `k ≥ 0`, of the generators and logical operators, and with each
  other); `Table92.pairing_M0_gen_neg_one`: `M₀` anticommutes with `D⁻¹ M₃`.
* `Table92.form_M0_truncGen`, `Table92.M0_mem_terminated_hat`,
  `Table92.truncated_hat_le_terminated_hat`: `M₀` together with the shifted generators in the
  window generate a stabilizer code.

## Book errata

* Definition 9.4 defines a code to be catastrophic when all its decoders are; since the
  lowest-weight decoder satisfies `wt R_Q ≤ 2 wt Q`, no stabilizer convolutional code is
  catastrophic in this sense (`QConvCode.not_isCatastrophic`).
-/

open Finset Matrix Module
open scoped AddMonoidAlgebra

noncomputable section

namespace Convolutional

open Viterbi

/-! ### Blocks and weight of Paulis on the infinite chain -/

section QWeight

variable {ι : Type*} [Fintype ι]

/-- The number of qubits on which the Pauli `v` of the infinite chain acts nontrivially: the sum
over its blocks of their weights (a qubit of type `Y` counts once). -/
def qwt (v : Symp ι F2[ℤ]) : ℕ := ∑ g ∈ supp v, Symp.weight (blk v g)

theorem qwt_eq_sum_of_subset {v : Symp ι F2[ℤ]} {S : Finset ℤ} (h : supp v ⊆ S) :
    qwt v = ∑ g ∈ S, Symp.weight (blk v g) :=
  Finset.sum_subset h fun g _ hg => by rw [blk_eq_zero_of_notMem_supp hg, Symp.weight_zero]

theorem qwt_delay_smul (v : Symp ι F2[ℤ]) (c : ℤ) : qwt (delay c • v) = qwt v := by
  have hsub : supp (delay c • v) ⊆ (supp v).image (· + c) := fun g hg => by
    rw [mem_supp, blk_delay_smul] at hg
    exact Finset.mem_image.2 ⟨g - c, mem_supp.2 hg, by ring⟩
  rw [qwt_eq_sum_of_subset hsub, Finset.sum_image fun x _ y _ h => by simpa using h, qwt]
  simp

theorem weight_blk_le_qwt (v : Symp ι F2[ℤ]) (g : ℤ) : Symp.weight (blk v g) ≤ qwt v := by
  by_cases hg : g ∈ supp v
  · exact Finset.single_le_sum (f := fun g => Symp.weight (blk v g)) (fun _ _ => Nat.zero_le _) hg
  · rw [blk_eq_zero_of_notMem_supp hg, Symp.weight_zero]; exact Nat.zero_le _

theorem weight_blk_add_le_qwt (v : Symp ι F2[ℤ]) {g h : ℤ} (hgh : g ≠ h) :
    Symp.weight (blk v g) + Symp.weight (blk v h) ≤ qwt v := by
  rw [qwt_eq_sum_of_subset (Finset.subset_union_left (s₂ := {g, h}))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_right (s₁ := supp v)) fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hgh]

theorem weight_blk_add_add_le_qwt (v : Symp ι F2[ℤ]) {g h k : ℤ} (hgh : g ≠ h) (hgk : g ≠ k)
    (hhk : h ≠ k) :
    Symp.weight (blk v g) + Symp.weight (blk v h) + Symp.weight (blk v k) ≤ qwt v := by
  rw [qwt_eq_sum_of_subset (Finset.subset_union_left (s₂ := {g, h, k}))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_right (s₁ := supp v)) fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp [hgh, hgk]), Finset.sum_pair hhk, add_assoc]

/-- The window of `W` blocks of a Pauli has at most its weight. -/
theorem weight_windowSymp_le (v : Symp ι F2[ℤ]) (a : ℤ) (W : ℕ) :
    Symp.weight (windowSymp a W v) ≤ qwt v := by
  classical
  rw [Symp.weight_eq_sum_block]
  simp only [block_windowSymp]
  rw [← Finset.sum_image (f := fun g => Symp.weight (blk v g)) (s := Finset.univ)
    (g := fun t : Fin W => a + (t : ℤ)) fun x _ y _ h => Fin.ext (by simpa using h)]
  calc ∑ g ∈ Finset.univ.image (fun t : Fin W => a + (t : ℤ)), Symp.weight (blk v g)
      = ∑ g ∈ Finset.univ.image (fun t : Fin W => a + (t : ℤ)) ∩ supp v,
          Symp.weight (blk v g) :=
        (Finset.sum_subset Finset.inter_subset_left fun g hg hg' => by
          rw [blk_eq_zero_of_notMem_supp fun h => hg' (Finset.mem_inter.2 ⟨hg, h⟩),
            Symp.weight_zero]).symm
    _ ≤ qwt v := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => Nat.zero_le _

/-- The symplectic product of two Paulis of the infinite chain, as a sum over any set of
blocks outside of which the blockwise products vanish. -/
theorem pairing_eq_sum_of {v w : Symp ι F2[ℤ]} (T : Finset ℤ)
    (h : ∀ g ∉ T, Symp.form (blk v g) (blk w g) = 0) :
    pairing v w = ∑ g ∈ T, Symp.form (blk v g) (blk w g) :=
  finsum_eq_sum_of_support_subset _ fun g hg => by
    by_contra hT; exact hg (h g hT)

end QWeight

/-! ### The syndrome of the terminated code and the quantum Viterbi decoder -/

namespace QConvCode

variable {ι κ : Type*} [Fintype ι] (Q : QConvCode ι κ)

/-- The syndrome of the Pauli `e` on the terminated code with `W` blocks: its symplectic products
with the shifted generators `D^k M_j` lying in the window. -/
def syndrome (W : ℕ) (e : Symp (Fin W × ι) F2) : Q.FitsIn 0 W → F2 :=
  fun p => Symp.form e (Q.truncGen 0 W p)

/-- The time at which the syndrome bit of the shifted generator `D^k M_j` is checked: the last
block it can reach, `min (k + m, W - 1)`. -/
def checkTime (m W : ℕ) (p : Q.FitsIn 0 W) : ℕ := (min (p.val.1 + m) ((W : ℤ) - 1)).toNat

/-- The syndrome bit of the shifted generator `p`, read on the window `w` of the error at its
check time. -/
def localSyn (m W : ℕ) (p : Q.FitsIn 0 W) (w : Fin (m + 1) → Symp ι F2) : F2 :=
  ∑ d : Fin (m + 1), if (d : ℕ) ≤ Q.checkTime m W p then
    Symp.form (w d) (blk (delay p.val.1 • Q.gen p.val.2) ((Q.checkTime m W p - d : ℕ) : ℤ)) else 0

/-- The trellis of the quantum Viterbi algorithm (Gottesman, Algorithm 9.2) for the code
terminated to `W` blocks with measured syndrome `σ`: the symbols are the Pauli errors on a
block, of cost their weight, and at time `i` the error must reproduce the syndrome bits of the
generators checked at time `i`. -/
abbrev syndTrellis (m W : ℕ) (σ : Q.FitsIn 0 W → F2) : Trellis (Symp ι F2) ℕ where
  m := m
  pad := 0
  ok i w := by
    classical
    exact decide (∀ p : Q.FitsIn 0 W, Q.checkTime m W p = i → Q.localSyn m W p w = σ p)
  cost _ a := Symp.weight a

/-- The Pauli error on `W` blocks as a sequence of block errors. -/
def errSeq {W : ℕ} (e : Symp (Fin W × ι) F2) : ℕ → Symp ι F2 :=
  fun t => if h : t < W then Symp.block ⟨t, h⟩ e else 0

/-- The Pauli error on `W` blocks made of the first `W` block errors of a sequence. -/
def ofSeq (W : ℕ) (y : ℕ → Symp ι F2) : Symp (Fin W × ι) F2 :=
  Sum.elim (fun q => y q.1 (Sum.inl q.2)) (fun q => y q.1 (Sum.inr q.2))

omit [Fintype ι] in
@[simp] theorem block_ofSeq (W : ℕ) (y : ℕ → Symp ι F2) (t : Fin W) :
    Symp.block t (ofSeq W y) = y t := by
  funext u; cases u <;> rfl

omit [Fintype ι] in
@[simp] theorem ofSeq_errSeq {W : ℕ} (e : Symp (Fin W × ι) F2) : ofSeq W (errSeq e) = e := by
  funext u; rcases u with ⟨t, i⟩ | ⟨t, i⟩ <;> simp [ofSeq, errSeq]

variable {Q} {m : ℕ}

theorem form_windowSymp_right (W : ℕ) (e : Symp (Fin W × ι) F2) (v : Symp ι F2[ℤ]) :
    Symp.form e (windowSymp 0 W v) = ∑ t : Fin W, Symp.form (Symp.block t e) (blk v t) := by
  rw [Symp.form_eq_sum_block]
  simp

/-- **The syndrome bits are local.** If the generators reach over `m + 1` blocks, the syndrome
bit of each shifted generator is read off the window of the error at its check time. -/
theorem syndrome_eq_localSyn (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) {W : ℕ}
    (e : Symp (Fin W × ι) F2) (σ : Q.FitsIn 0 W → F2) (p : Q.FitsIn 0 W) :
    Q.syndrome W e p =
      Q.localSyn m W p ((Q.syndTrellis m W σ).win (errSeq e) (Q.checkTime m W p)) := by
  set v := delay p.val.1 • Q.gen p.val.2
  set τ := Q.checkTime m W p
  have hv : SupportedIn v p.val.1 (m + 1) := by simpa using (hQ p.val.2).delay_smul p.val.1
  have hblk : ∀ t : ℤ, blk v t ≠ 0 → p.val.1 ≤ t ∧ t ≤ p.val.1 + m ∧ 0 ≤ t ∧ t < W := by
    intro t ht
    obtain ⟨u, hu⟩ : ∃ u, (v u).coeff t ≠ 0 := by
      by_contra h; push Not at h; exact ht (funext h)
    have h1 := hv u t hu
    have h2 := p.property u t hu
    push_cast at h1 h2
    omega
  set φ : ℕ → Symp ι F2 → F2 := fun t a => Symp.form a (blk v t) with hφ
  have hloc : ∀ t a, φ t a ≠ 0 → τ ≤ t + (Q.syndTrellis m W σ).m ∧ t ≤ τ := by
    intro t a h
    have hb : blk v t ≠ 0 := fun h0 => h (by simp [hφ, h0])
    have := hblk t hb
    change τ ≤ t + m ∧ t ≤ τ
    simp only [τ, checkTime]
    omega
  have h0 : ∀ t, φ t 0 = 0 := fun t => by simp [hφ]
  have h1 : Q.syndrome W e p = ∑ t ∈ range (max W (τ + 1)), φ t (errSeq e t) := by
    have hW : ∑ t ∈ range W, φ t (errSeq e t) = ∑ t ∈ range (max W (τ + 1)), φ t (errSeq e t) :=
      Finset.sum_subset (Finset.range_subset_range.2 (le_max_left W (τ + 1))) fun t _ ht => by
        simp only [Finset.mem_range] at ht
        simp [errSeq, ht, h0]
    rw [← hW, ← Fin.sum_univ_eq_sum_range (fun t => φ t (errSeq e t)), syndrome, truncGen,
      form_windowSymp_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [hφ, errSeq, v]
  rw [h1, (Q.syndTrellis m W σ).sum_range_eq_sum_win φ (by omega) hloc]
  rfl

variable (Q)

/-- The quantum Viterbi decoder (Gottesman, Algorithm 9.2): given the syndrome of an error `r`
on the code terminated to `W` blocks, run the Viterbi algorithm for `W` steps and return the
weight and the estimated error. -/
def viterbiDecode [DecidableEq ι] (m W : ℕ) (σ : Q.FitsIn 0 W → F2) :
    Option (ℕ × Symp (Fin W × ι) F2) :=
  ((Q.syndTrellis m W σ).decode (Finset.univ : Finset (Symp ι F2)).toList W).map
    fun p => (p.1, ofSeq W p.2)

variable {Q}

theorem checkTime_lt {W : ℕ} (p : Q.FitsIn 0 W) (hW : 0 < W) : Q.checkTime m W p < W := by
  simp only [checkTime]; omega

/-- Feasible paths of the trellis are the sequences of block errors with the right syndrome. -/
theorem feasible_syndTrellis_iff (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) {W : ℕ}
    (σ : Q.FitsIn 0 W → F2) (y : ℕ → Symp ι F2) :
    (Q.syndTrellis m W σ).Feasible W y ↔ (0 < W → Q.syndrome W (ofSeq W y) = σ) := by
  classical
  have hwin : ∀ i < W, (Q.syndTrellis m W σ).win y i =
      (Q.syndTrellis m W σ).win (errSeq (ofSeq W y)) i := fun i hi =>
    (Q.syndTrellis m W σ).win_congr fun t ht => by
      simp [errSeq, show t < W by omega, block_ofSeq]
  constructor
  · intro hf hW
    funext p
    have hp := hf _ (checkTime_lt (m := m) p hW)
    simp only [decide_eq_true_eq] at hp
    rw [syndrome_eq_localSyn hQ _ σ, ← hwin _ (checkTime_lt (m := m) p hW)]
    exact hp p rfl
  · intro hs i hi
    simp only [decide_eq_true_eq]
    intro p hp
    rw [← hp, hwin _ (by omega), ← syndrome_eq_localSyn hQ, hs (by omega)]

/-! ### Arbitrary per-block costs -/

section Cost

variable (Q) {C : Type*}

/-- The trellis of the quantum Viterbi algorithm with an arbitrary cost `cost t P` of the
Pauli error `P` on block `t` (Gottesman, Algorithm 9.2: "the probability (or weight) of `P`"):
the constraints are those of `QConvCode.syndTrellis`, the measured syndrome `σ`. -/
abbrev syndTrellisCost (m W : ℕ) (σ : Q.FitsIn 0 W → F2) (cost : ℕ → Symp ι F2 → C) :
    Trellis (Symp ι F2) C where
  m := m
  pad := 0
  ok := (Q.syndTrellis m W σ).ok
  cost := cost

/-- The total cost `∑_t cost t (e_t)` of a Pauli error `e` on the code terminated to `W`
blocks. -/
def blockCost [AddCommMonoid C] (cost : ℕ → Symp ι F2 → C) (W : ℕ)
    (e : Symp (Fin W × ι) F2) : C :=
  ∑ t : Fin W, cost t (Symp.block t e)

/-- The quantum Viterbi decoder with per-block costs: run the Viterbi algorithm for `W` steps
on the syndrome trellis with costs `cost`, and return the cost and the estimated error. -/
def viterbiDecodeCost [DecidableEq ι] [AddCommMonoid C] [LinearOrder C] (m W : ℕ)
    (σ : Q.FitsIn 0 W → F2) (cost : ℕ → Symp ι F2 → C) : Option (C × Symp (Fin W × ι) F2) :=
  ((Q.syndTrellisCost m W σ cost).decode (Finset.univ : Finset (Symp ι F2)).toList W).map
    fun p => (p.1, ofSeq W p.2)

variable {Q} {m : ℕ}

/-- The feasible paths of the trellis with costs are those of `QConvCode.syndTrellis`: the
sequences of block errors with the measured syndrome. -/
theorem feasible_syndTrellisCost_iff (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) {W : ℕ}
    (σ : Q.FitsIn 0 W → F2) (cost : ℕ → Symp ι F2 → C) (y : ℕ → Symp ι F2) :
    (Q.syndTrellisCost m W σ cost).Feasible W y ↔ (0 < W → Q.syndrome W (ofSeq W y) = σ) :=
  feasible_syndTrellis_iff hQ σ y

theorem total_syndTrellisCost [AddCommMonoid C] {W : ℕ} (σ : Q.FitsIn 0 W → F2)
    (cost : ℕ → Symp ι F2 → C) (y : ℕ → Symp ι F2) :
    (Q.syndTrellisCost m W σ cost).total W y = blockCost cost W (ofSeq W y) := by
  rw [Trellis.total, blockCost, ← Fin.sum_univ_eq_sum_range (fun t => cost t (y t))]
  simp

/-- **Correctness of the quantum Viterbi algorithm with arbitrary per-block costs**
(Gottesman, Algorithm 9.2). For a convolutional code whose generators reach over `m + 1`
blocks, terminated to `W` blocks, any cost function with values in a linearly ordered additive
monoid, and the syndrome of any error `r`, the decoder returns a Pauli `e` with the same
syndrome and total cost `c`, and no Pauli with that syndrome has smaller total cost. -/
theorem viterbiDecodeCost_spec [DecidableEq ι] [AddCommMonoid C] [LinearOrder C]
    [IsOrderedAddMonoid C] (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) {W : ℕ}
    (cost : ℕ → Symp ι F2 → C) (r : Symp (Fin W × ι) F2) :
    ∃ c e, Q.viterbiDecodeCost m W (Q.syndrome W r) cost = some (c, e) ∧
      blockCost cost W e = c ∧ Q.syndrome W e = Q.syndrome W r ∧
      ∀ e', Q.syndrome W e' = Q.syndrome W r → c ≤ blockCost cost W e' := by
  set T := Q.syndTrellisCost m W (Q.syndrome W r) cost
  have halph : ∀ a : Symp ι F2, a ∈ (Finset.univ : Finset (Symp ι F2)).toList := by simp
  have hW0 : ∀ e e' : Symp (Fin W × ι) F2, ¬0 < W → Q.syndrome W e = Q.syndrome W e' :=
    fun e e' hW => by
      have : W = 0 := by omega
      subst this; exact congrArg _ (Subsingleton.elim _ _)
  have hfeas : ∀ e', Q.syndrome W e' = Q.syndrome W r → T.Feasible W (errSeq e') :=
    fun e' he' => (feasible_syndTrellisCost_iff hQ _ _ _).2 fun _ => by rw [ofSeq_errSeq, he']
  cases hd : T.decode (Finset.univ : Finset (Symp ι F2)).toList W with
  | none => exact absurd (hfeas r rfl) ((T.decode_eq_none_iff halph _).1 hd _)
  | some p =>
    obtain ⟨c, y⟩ := p
    obtain ⟨hf, hc, hopt⟩ := T.decode_spec halph hd
    have hs := (feasible_syndTrellisCost_iff hQ _ cost y).1 hf
    refine ⟨c, ofSeq W y, by simp [viterbiDecodeCost, T, hd], by
      rw [← hc, total_syndTrellisCost], ?_, fun e' he' => ?_⟩
    · by_cases hW : 0 < W
      · exact hs hW
      · exact hW0 _ _ hW
    · have := hopt _ (hfeas e' he')
      rwa [total_syndTrellisCost, ofSeq_errSeq] at this

/-- With the Pauli weight as the cost of a block, the decoder with costs is a lowest-weight
decoder: `QConvCode.viterbiDecode_spec` is the special case `cost t P = wt P`. -/
theorem blockCost_weight {W : ℕ} (e : Symp (Fin W × ι) F2) :
    blockCost (fun _ (a : Symp ι F2) => Symp.weight a) W e = Symp.weight e := by
  classical
  rw [blockCost, Symp.weight_eq_sum_block]

end Cost

/-- **Correctness of the quantum Viterbi algorithm** (Gottesman, Algorithm 9.2). For a
convolutional code whose generators reach over `m + 1` blocks, terminated to `W` blocks, and the
syndrome of any error `r`, the quantum Viterbi decoder returns a Pauli `e` with the same
syndrome, of weight `c`, and no Pauli with that syndrome has weight less than `c`: the decoder
finds a lowest-weight error consistent with the syndrome (a most likely error for i.i.d.
depolarizing noise, `Viterbi.Trellis.decode_maximizes_likelihood`). -/
theorem viterbiDecode_spec [DecidableEq ι] (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) {W : ℕ}
    (r : Symp (Fin W × ι) F2) :
    ∃ c e, Q.viterbiDecode m W (Q.syndrome W r) = some (c, e) ∧ Symp.weight e = c ∧
      Q.syndrome W e = Q.syndrome W r ∧
      ∀ e', Q.syndrome W e' = Q.syndrome W r → c ≤ Symp.weight e' := by
  have h := viterbiDecodeCost_spec hQ (fun _ => Symp.weight) r
  simp only [blockCost_weight] at h
  exact h

/-! ### Catastrophic decoders (Definition 9.4) -/

variable (Q)

/-- A decoder for the terminated codes `Q_W` (Gottesman, Definition 9.4): for each number `W` of
blocks and each syndrome, a Pauli correction. -/
def Decoder : Type _ := ∀ W : ℕ, (Q.FitsIn 0 W → F2) → Symp (Fin W × ι) F2

variable {Q}

/-- A decoder is valid when its correction has the measured syndrome, for every syndrome of an
actual error. -/
def Decoder.IsValid (D : Q.Decoder) : Prop :=
  ∀ W (e : Symp (Fin W × ι) F2), Q.syndrome W (D W (Q.syndrome W e)) = Q.syndrome W e

/-- A decoder returns lowest-weight corrections. -/
def Decoder.IsMinWeight (D : Q.Decoder) : Prop :=
  ∀ W (e : Symp (Fin W × ι) F2), Symp.weight (D W (Q.syndrome W e)) ≤ Symp.weight e

variable (Q)

/-- The residual `R_Q = P_σ Q` of the error `Q` (a Pauli of the infinite chain, read on the
first `W` blocks) after the correction `P_σ` chosen by the decoder for its syndrome `σ`. -/
def residual (D : Q.Decoder) (W : ℕ) (e : Symp ι F2[ℤ]) : Symp (Fin W × ι) F2 :=
  D W (Q.syndrome W (windowSymp 0 W e)) + windowSymp 0 W e

/-- A catastrophic decoder (Gottesman, Definition 9.4): some error has residuals of unbounded
weight as the code grows. -/
def Decoder.IsCatastrophic (D : Q.Decoder) : Prop :=
  ∃ e : Symp ι F2[ℤ], ¬BddAbove (Set.range fun W => Symp.weight (Q.residual D W e))

/-- A catastrophic code (Gottesman, Definition 9.4): every valid decoder is catastrophic. -/
def IsCatastrophic : Prop := ∀ D : Q.Decoder, D.IsValid → D.IsCatastrophic

variable {Q}

/-- For a valid decoder the residual `R_Q` has trivial syndrome: it is a logical operator
(Gottesman, Definition 9.4). -/
theorem syndrome_residual {D : Q.Decoder} (hD : D.IsValid) (W : ℕ) (e : Symp ι F2[ℤ]) :
    Q.syndrome W (Q.residual D W e) = 0 := by
  funext p
  simp only [residual, syndrome, map_add, LinearMap.add_apply, Pi.zero_apply]
  have := congrFun (hD W (windowSymp 0 W e)) p
  simp only [syndrome] at this
  rw [this, ← two_mul, show (2 : F2) = 0 from rfl, zero_mul]

/-- A lowest-weight decoder has `wt R_Q ≤ 2 wt Q`. -/
theorem weight_residual_le {D : Q.Decoder} (hD : D.IsMinWeight) (W : ℕ) (e : Symp ι F2[ℤ]) :
    Symp.weight (Q.residual D W e) ≤ 2 * qwt e := by
  refine (Symp.weight_add_le _ _).trans ?_
  have h1 := hD W (windowSymp 0 W e)
  have h2 := weight_windowSymp_le e 0 W
  omega

/-- **Lowest-weight decoders are not catastrophic.** -/
theorem not_isCatastrophic_of_minWeight {D : Q.Decoder} (hD : D.IsMinWeight) :
    ¬D.IsCatastrophic := by
  rintro ⟨e, he⟩
  exact he ⟨2 * qwt e, by rintro _ ⟨W, rfl⟩; exact weight_residual_le hD W e⟩

variable (Q)

/-- A lowest-weight decoder, chosen by well-founded minimisation. -/
def minWeightDecoder : Q.Decoder := fun W σ => by
  classical
  exact if h : ∃ e : Symp (Fin W × ι) F2, Q.syndrome W e = σ then
    (WellFounded.min (measure fun e : Symp (Fin W × ι) F2 => Symp.weight e).wf
      {e | Q.syndrome W e = σ} h) else 0

variable {Q}

theorem minWeightDecoder_spec (W : ℕ) (e : Symp (Fin W × ι) F2) :
    Q.syndrome W (Q.minWeightDecoder W (Q.syndrome W e)) = Q.syndrome W e ∧
      Symp.weight (Q.minWeightDecoder W (Q.syndrome W e)) ≤ Symp.weight e := by
  classical
  have h : ∃ e' : Symp (Fin W × ι) F2, Q.syndrome W e' = Q.syndrome W e := ⟨e, rfl⟩
  simp only [minWeightDecoder, dite_eq_left h]
  refine ⟨WellFounded.min_mem _ {e' | Q.syndrome W e' = Q.syndrome W e} h, ?_⟩
  exact not_lt.1 (WellFounded.not_lt_min (measure fun e : Symp (Fin W × ι) F2 =>
    Symp.weight e).wf {e' | Q.syndrome W e' = Q.syndrome W e} (x := e) rfl)

/-- **No stabilizer convolutional code is catastrophic** in the sense of Gottesman,
Definition 9.4: the lowest-weight decoder is valid and not catastrophic. (This is an erratum:
the definition as written is vacuous for codes.) -/
theorem not_isCatastrophic : ¬Q.IsCatastrophic := fun h =>
  not_isCatastrophic_of_minWeight (D := Q.minWeightDecoder)
    (fun W e => (minWeightDecoder_spec W e).2) (h _ fun W e => (minWeightDecoder_spec W e).1)

variable (Q)

/-- The quantum Viterbi decoder as a decoder for all the terminated codes. -/
def viterbiDecoder [DecidableEq ι] (m : ℕ) : Q.Decoder := fun W σ =>
  match Q.viterbiDecode m W σ with
  | some p => p.2
  | none => 0

variable {Q}

theorem viterbiDecoder_isValid_isMinWeight [DecidableEq ι]
    (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) :
    (Q.viterbiDecoder m).IsValid ∧ (Q.viterbiDecoder m).IsMinWeight := by
  refine ⟨fun W e => ?_, fun W e => ?_⟩ <;>
  · obtain ⟨c, e', hd, hc, hs, hopt⟩ := viterbiDecode_spec hQ e
    simp only [viterbiDecoder, hd]
    first | exact hs | exact hc ▸ hopt e rfl

/-- **The quantum Viterbi decoder is not catastrophic**: it has `wt R_Q ≤ 2 wt Q`. -/
theorem viterbiDecoder_not_isCatastrophic [DecidableEq ι]
    (hQ : ∀ j, SupportedIn (Q.gen j) 0 (m + 1)) : ¬(Q.viterbiDecoder m).IsCatastrophic :=
  not_isCatastrophic_of_minWeight (viterbiDecoder_isValid_isMinWeight hQ).2

end QConvCode

/-! ### Detecting errors of weight at most two -/

section Detection

variable {ι κ : Type*} [Fintype ι] {Q : QConvCode ι κ}

theorem QConvCode.IsLogical.delay_smul {v : Symp ι F2[ℤ]} (h : Q.IsLogical v) (c : ℤ) :
    Q.IsLogical (delay c • v) := fun j => by rw [polyForm_smul_left, h j, mul_zero]

/-- A logical operator commutes with every shift of every generator, block by block. -/
theorem QConvCode.IsLogical.pairing_eq_zero {v : Symp ι F2[ℤ]} (h : Q.IsLogical v) (j : κ)
    (k : ℤ) : pairing v (delay k • Q.gen j) = 0 := by
  rw [← coeff_polyForm, h j]; rfl

/-- The symplectic product of a Pauli with a shifted generator, as a sum over a set of blocks
outside of which one of the two vanishes. -/
theorem pairing_delay_eq_sum {v w : Symp ι F2[ℤ]} (k : ℤ) (T : Finset ℤ)
    (h : ∀ g ∉ T, blk v g = 0 ∨ blk w (g - k) = 0) :
    pairing v (delay k • w) = ∑ g ∈ T, Symp.form (blk v g) (blk w (g - k)) := by
  rw [pairing_eq_sum_of T fun g hg => ?_]
  · simp
  · rcases h g hg with h' | h' <;> simp [h']

omit [Fintype ι] in
/-- The blocks of a vector supported in a window vanish outside the window. -/
theorem blk_eq_zero_of_supportedIn {w : Symp ι F2[ℤ]} {a : ℤ} {L : ℕ} (hw : SupportedIn w a L)
    {g : ℤ} (hg : ¬(a ≤ g ∧ g < a + L)) : blk w g = 0 :=
  funext fun u => (hw u).coeff_eq_zero hg

/-- **A criterion for detecting all errors of weight at most two**, for a code whose generators
reach over two consecutive blocks: if every nonzero Pauli of weight at most `2` on one block
anticommutes with one of the two halves `M_j[0]`, `M_j[1]` of some generator, and every pair of
single-qubit errors on two consecutive blocks is detected by the three shifts of some generator
that see them, then the only Pauli of weight at most `2` commuting with all shifts of all
generators is the identity. -/
theorem QConvCode.eq_zero_of_isLogical_of_qwt_le_two (hQ : ∀ j, SupportedIn (Q.gen j) 0 2)
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (blk (Q.gen j) 0) ≠ 0 ∨ Symp.form e (blk (Q.gen j) 1) ≠ 0)
    (h2 : ∀ e : Symp ι F2, Symp.weight e = 1 → ∀ e' : Symp ι F2, Symp.weight e' = 1 →
      ∃ j, Symp.form e (blk (Q.gen j) 1) ≠ 0 ∨
        Symp.form e (blk (Q.gen j) 0) + Symp.form e' (blk (Q.gen j) 1) ≠ 0 ∨
        Symp.form e' (blk (Q.gen j) 0) ≠ 0)
    {v : Symp ι F2[ℤ]} (hlog : Q.IsLogical v) (hw : qwt v ≤ 2) : v = 0 := by
  classical
  by_contra hv
  obtain ⟨g0, hg0⟩ : ∃ g, blk v g ≠ 0 := by
    by_contra h; push Not at h; exact hv (eq_zero_iff_forall_blk.2 h)
  have hne : (supp v).Nonempty := ⟨g0, mem_supp.2 hg0⟩
  set a := (supp v).min' hne
  set v' := delay (-a) • v with hv'
  have hlog' : Q.IsLogical v' := hlog.delay_smul (-a)
  have hw' : qwt v' ≤ 2 := by rw [hv', qwt_delay_smul]; exact hw
  have hb : ∀ g, blk v' g = blk v (g + a) := fun g => by simp [hv']
  have hneg : ∀ g < 0, blk v' g = 0 := fun g hg => by
    rw [hb]
    refine blk_eq_zero_of_notMem_supp fun hmem => ?_
    have := (supp v).min'_le _ hmem
    omega
  have h0 : blk v' 0 ≠ 0 := by rw [hb, zero_add]; exact mem_supp.1 ((supp v).min'_mem hne)
  -- a shift of a generator sees two consecutive blocks
  have hsyn : ∀ j t, Symp.form (blk v' t) (blk (Q.gen j) 0) +
      Symp.form (blk v' (t + 1)) (blk (Q.gen j) 1) = 0 := by
    intro j t
    have h := hlog'.pairing_eq_zero j t
    rw [pairing_delay_eq_sum t {t, t + 1} fun g hg => Or.inr
      (blk_eq_zero_of_supportedIn (hQ j) (by simp at hg; omega))] at h
    simpa using h
  have hm := fun j => by simpa [hneg (-1) (by norm_num)] using hsyn j (-1)
  have h01 := weight_blk_add_le_qwt v' (g := 0) (h := 1) (by norm_num)
  by_cases he1 : blk v' 1 = 0
  · obtain ⟨j, hj | hj⟩ := h1 _ (by omega) h0
    · exact hj (by simpa [he1] using hsyn j 0)
    · exact hj (hm j)
  · have hw0 : Symp.weight (blk v' 0) ≠ 0 := by rwa [Ne, Symp.weight_eq_zero]
    have hw1 : Symp.weight (blk v' 1) ≠ 0 := by rwa [Ne, Symp.weight_eq_zero]
    have he2 : blk v' 2 = 0 := by
      have := weight_blk_add_add_le_qwt v' (g := 0) (h := 1) (k := 2) (by norm_num)
        (by norm_num) (by norm_num)
      rw [← Symp.weight_eq_zero]; omega
    obtain ⟨j, hj | hj | hj⟩ := h2 _ (show Symp.weight (blk v' 0) = 1 by omega) _
      (show Symp.weight (blk v' 1) = 1 by omega)
    · exact hj (hm j)
    · exact hj (by simpa using hsyn j 0)
    · exact hj (by simpa [he2] using hsyn j 1)

/-- The infinite code has distance at least `d`: every logical operator outside the stabilizer
acts on at least `d` qubits. -/
def QConvCode.DistGE (Q : QConvCode ι κ) (d : ℕ) : Prop :=
  ∀ v, Q.IsLogical v → v ∉ Q.stabModule → d ≤ qwt v

/-- Elements of the stabilizer commute with all shifts of every logical operator. -/
theorem QConvCode.polyForm_eq_zero_of_mem_stabModule_of_isLogical {v w : Symp ι F2[ℤ]}
    (hv : v ∈ Q.stabModule) (hw : Q.IsLogical w) : polyForm v w = 0 := by
  rw [polyForm_eq_zero_comm]
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hw j
  | zero => simp
  | add x y _ _ hx hy => rw [polyForm_add_right, hx, hy, add_zero]
  | smul f x _ hx => rw [polyForm_smul_right, hx, mul_zero]

/-- A logical operator with a conjugate partner is not in the stabilizer. -/
theorem QConvCode.notMem_stabModule_of_polyForm_eq_one {v w : Symp ι F2[ℤ]}
    (hw : Q.IsLogical w) (h : polyForm v w = 1) : v ∉ Q.stabModule := fun hv => by
  have := Q.polyForm_eq_zero_of_mem_stabModule_of_isLogical hv hw
  rw [h] at this
  exact one_ne_zero this

end Detection

@[simp] theorem coeff_one_int (k : ℤ) : (1 : F2[ℤ]).coeff k = if k = 0 then 1 else 0 := by
  rw [← delay_zero, coeff_delay]; simp [eq_comm]

/-- The polynomials `0`, `1`, `D`, `1 + D` are supported in `[0, 2)`. -/
theorem polySupportedIn_of_mem {f : F2[ℤ]} (hf : f ∈ ({0, 1, delay 1, 1 + delay 1} : Set F2[ℤ])) :
    PolySupportedIn f 0 2 := by
  have h0 : PolySupportedIn (1 : F2[ℤ]) 0 2 := fun k hk => by
    rw [coeff_one_int] at hk; split_ifs at hk with h <;> [omega; exact absurd rfl hk]
  have h1 : PolySupportedIn (delay 1 : F2[ℤ]) 0 2 := fun k hk => by
    rw [coeff_delay] at hk; split_ifs at hk with h <;> [omega; exact absurd rfl hk]
  rcases hf with rfl | rfl | rfl | rfl
  · intro k hk; simp at hk
  · exact h0
  · exact h1
  · exact h0.add h1

/-! ### Distance and terminators of the code of Table 9.2 -/

namespace Table92

/-- The two halves `M_j[0]`, `M_j[1]` of the generators (9.13)–(9.16). -/
def half : Fin 4 → Fin 2 → Symp (Fin 5) F2 :=
  ![![Symp.mk ![1, 0, 0, 1, 0] ![0, 1, 1, 0, 0], 0],
    ![Symp.mk ![0, 1, 0, 0, 1] ![0, 0, 1, 1, 0], 0],
    ![Symp.mk ![0, 0, 1, 0, 0] ![0, 0, 0, 1, 1], Symp.mk ![1, 0, 0, 0, 0] 0],
    ![Symp.mk ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1], Symp.mk ![0, 1, 0, 0, 0] ![1, 0, 0, 0, 0]]]

theorem blk_gen (j : Fin 4) (t : Fin 2) : blk (gen j) t = half j t := by
  funext u
  rcases u with i | i <;> fin_cases j <;> fin_cases t <;> fin_cases i <;>
    simp [gen, half, coeff_delay]

theorem supportedIn_gen (j : Fin 4) : SupportedIn (gen j) 0 2 := by
  intro u
  rcases u with i | i <;> fin_cases j <;> fin_cases i <;>
    exact polySupportedIn_of_mem (by simp [gen])

set_option maxRecDepth 100000 in
theorem eq_zero_of_isLogical_of_qwt_le_two {v : Symp (Fin 5) F2[ℤ]} (hlog : code.IsLogical v)
    (hw : qwt v ≤ 2) : v = 0 := by
  refine code.eq_zero_of_isLogical_of_qwt_le_two supportedIn_gen (fun e he he0 => ?_)
    (fun e he e' he' => ?_) hlog hw
  · have key : ∀ e : Symp (Fin 5) F2, Symp.weight e ≤ 2 → e ≠ 0 →
        ∃ j, Symp.form e (half j 0) ≠ 0 ∨ Symp.form e (half j 1) ≠ 0 := by decide
    simpa [code, ← blk_gen] using key e he he0
  · have key : ∀ e : Symp (Fin 5) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 5) F2,
        Symp.weight e' = 1 → ∃ j, Symp.form e (half j 1) ≠ 0 ∨
          Symp.form e (half j 0) + Symp.form e' (half j 1) ≠ 0 ∨
          Symp.form e' (half j 0) ≠ 0 := by decide
    simpa [code, ← blk_gen] using key e he e' he'

theorem qwt_logZ : qwt logZ = 3 := by
  have hs : supp logZ ⊆ {0, 1} := fun g hg => by
    rw [mem_supp] at hg
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    refine hg (funext fun u => ?_)
    rcases u with i | i <;> fin_cases i <;> simp [logZ, coeff_delay, h.1, Ne.symm h.2]
  have h0 : blk logZ 0 = Symp.mk ![0, 1, 0, 0, 0] ![0, 0, 0, 1, 0] := by
    funext u; rcases u with i | i <;> fin_cases i <;> simp [logZ, coeff_delay]
  have h1 : blk logZ 1 = Symp.mk ![1, 0, 0, 0, 0] 0 := by
    funext u; rcases u with i | i <;> fin_cases i <;> simp [logZ]
  rw [qwt_eq_sum_of_subset hs, Finset.sum_pair (by norm_num), h0, h1]
  decide

/-- **The code of Table 9.2 has distance 3** (Gottesman, p. 147): every logical operator
outside the stabilizer acts on at least three qubits, and `Z̄ = X I Z I X` acts on three. -/
theorem distance_eq_three : code.DistGE 3 ∧ ¬code.DistGE 4 := by
  refine ⟨fun v hlog hv => ?_, fun h => ?_⟩
  · by_contra hlt
    exact hv (eq_zero_of_isLogical_of_qwt_le_two hlog (by omega) ▸ Submodule.zero_mem _)
  · have := h logZ isLogical_logZ (code.notMem_stabModule_of_polyForm_eq_one isLogical_logX
      (by rw [← bar_polyForm, polyForm_logX_logZ, map_one]))
    rw [qwt_logZ] at this
    omega

/-- The terminator `M₀ = Z X` on the first two qubits (Table 9.2), produced by the initial
unitary `W`. -/
def M0 : Symp (Fin 5) F2[ℤ] := Symp.mk ![0, 1, 0, 0, 0] ![1, 0, 0, 0, 0]

theorem polyForm_M0_gen (j : Fin 4) : polyForm M0 (gen j) = ![0, 0, delay (-1), 0] j := by
  fin_cases j <;> simp [gen, M0, polyForm, dotBar, Fin.sum_univ_five]

theorem polyForm_M0_logX : polyForm M0 logX = delay (-1) := by
  simp [logX, M0, polyForm, dotBar, Fin.sum_univ_five]

theorem polyForm_M0_logZ : polyForm M0 logZ = delay (-1) := by
  simp [logZ, M0, polyForm, dotBar, Fin.sum_univ_five]

theorem coeff_delay_neg_one {k : ℤ} (hk : 0 ≤ k) : (delay (-1 : ℤ)).coeff k = 0 := by
  rw [coeff_delay, ite_eq_right (by omega)]

/-- **The terminator `M₀` commutes with the semi-infinite code** (Gottesman, Table 9.2): with
every shift `D^k M_j` and every logical operator `D^k X̄`, `D^k Z̄` for `k ≥ 0`; it anticommutes
with `D⁻¹ M₃`, which reaches before the start of the code, so it is a genuine boundary
generator and not an element of the normalizer of the infinite code. -/
theorem pairing_M0 {k : ℤ} (hk : 0 ≤ k) :
    (∀ j, pairing M0 (delay k • gen j) = 0) ∧ pairing M0 (delay k • logX) = 0 ∧
      pairing M0 (delay k • logZ) = 0 := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [← coeff_polyForm, polyForm_M0_gen]
    fin_cases j <;> simp [coeff_delay_neg_one hk]
  · rw [← coeff_polyForm, polyForm_M0_logX, coeff_delay_neg_one hk]
  · rw [← coeff_polyForm, polyForm_M0_logZ, coeff_delay_neg_one hk]

theorem pairing_M0_gen_neg_one : pairing M0 (delay (-1) • gen 2) = 1 := by
  rw [← coeff_polyForm, polyForm_M0_gen]; simp

theorem supportedIn_M0 : SupportedIn M0 0 1 := fun u k hk => by
  rcases u with i | i <;> fin_cases i <;> simp [M0] at hk ⊢ <;> omega

/-- The shifted generators lying in a window starting at block `0` are the shifts `D^k M_j` with
`k ≥ 0`, since every generator acts on block `0`. -/
theorem nonneg_of_fitsIn {W : ℕ} (p : code.FitsIn 0 W) : 0 ≤ p.val.1 := by
  have hj : ∀ j, blk (gen j) 0 ≠ 0 := fun j => by
    have := blk_gen j 0
    simp only [Fin.val_zero, Nat.cast_zero] at this
    rw [this]; clear this; revert j; decide
  have h0 := hj p.val.2
  obtain ⟨u, hu⟩ : ∃ u, (gen p.val.2 u).coeff 0 ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  have := p.property u p.val.1 (by simpa [code] using hu)
  omega

/-- **The terminated code of Table 9.2 with the terminator `M₀`**: on `W ≥ 1` blocks, the
window of `M₀` commutes with all the shifted generators lying in the window, so together they
generate a stabilizer code (`terminated`), whose stabilizer contains `M₀` and the terminated
code `QConvCode.truncated` of Table 9.2. -/
theorem form_M0_truncGen {W : ℕ} (hW : 0 < W) (p : code.FitsIn 0 W) :
    Symp.form (windowSymp 0 W M0) (code.truncGen 0 W p) = 0 := by
  rw [QConvCode.truncGen, form_windowSymp (supportedIn_M0.mono hW)]
  exact (pairing_M0 (nonneg_of_fitsIn p)).1 p.val.2

/-- The generators of the terminated code: `M₀` and the shifted generators in the window. -/
def termGen (W : ℕ) : Option (code.FitsIn 0 W) → Symp (Fin W × Fin 5) F2
  | none => windowSymp 0 W M0
  | some p => code.truncGen 0 W p

theorem form_termGen {W : ℕ} (hW : 0 < W) (a b : Option (code.FitsIn 0 W)) :
    Symp.form (termGen W a) (termGen W b) = 0 := by
  rcases a with _ | p <;> rcases b with _ | q
  · exact Symp.form_self _
  · exact form_M0_truncGen hW q
  · rw [Symp.form_eq_zero_comm]; exact form_M0_truncGen hW p
  · exact code.form_truncGen 0 W p q

/-- The terminated code of Table 9.2 on `W` blocks, with the terminator `M₀` produced by `W`. -/
def terminated (W : ℕ) (hW : 0 < W) : StabCode (Fin W × Fin 5) :=
  stabOfIsotropic (Submodule.span F2 (Set.range (termGen W))) (isIsotropic_span (form_termGen hW))

theorem truncated_hat_le_terminated_hat (W : ℕ) (hW : 0 < W) :
    (code.truncated 0 W).hat ≤ (terminated W hW).hat := by
  rw [QConvCode.hat_truncated, terminated, hat_stabOfIsotropic]
  exact Submodule.span_mono fun _ ⟨p, hp⟩ => ⟨some p, hp⟩

theorem M0_mem_terminated_hat (W : ℕ) (hW : 0 < W) :
    windowSymp 0 W M0 ∈ (terminated W hW).hat := by
  rw [terminated, hat_stabOfIsotropic]
  exact Submodule.subset_span ⟨none, rfl⟩

end Table92

/-! ### Distance and terminators of the code of Table 9.3 -/

namespace Table93

/-- The two halves `M_j[0]`, `M_j[1]` of the generators `M₁ = X X X | X Z Y`,
`M₂ = Z Z Z | Z Y X`. -/
def half : Fin 2 → Fin 2 → Symp (Fin 3) F2 :=
  ![![Symp.mk ![1, 1, 1] 0, Symp.mk ![1, 0, 1] ![0, 1, 1]],
    ![Symp.mk 0 ![1, 1, 1], Symp.mk ![0, 1, 1] ![1, 1, 0]]]

theorem blk_gen (j : Fin 2) (t : Fin 2) : blk (gen j) t = half j t := by
  funext u
  rcases u with i | i <;> fin_cases j <;> fin_cases t <;> fin_cases i <;>
    simp [gen, half, coeff_delay]

theorem supportedIn_gen (j : Fin 2) : SupportedIn (gen j) 0 2 := by
  intro u
  rcases u with i | i <;> fin_cases j <;> fin_cases i <;>
    exact polySupportedIn_of_mem (by simp [gen])

set_option maxRecDepth 100000 in
theorem eq_zero_of_isLogical_of_qwt_le_two {v : Symp (Fin 3) F2[ℤ]} (hlog : code.IsLogical v)
    (hw : qwt v ≤ 2) : v = 0 := by
  refine code.eq_zero_of_isLogical_of_qwt_le_two supportedIn_gen (fun e he he0 => ?_)
    (fun e he e' he' => ?_) hlog hw
  · have key : ∀ e : Symp (Fin 3) F2, Symp.weight e ≤ 2 → e ≠ 0 →
        ∃ j, Symp.form e (half j 0) ≠ 0 ∨ Symp.form e (half j 1) ≠ 0 := by decide
    simpa [code, ← blk_gen] using key e he he0
  · have key : ∀ e : Symp (Fin 3) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 3) F2,
        Symp.weight e' = 1 → ∃ j, Symp.form e (half j 1) ≠ 0 ∨
          Symp.form e (half j 0) + Symp.form e' (half j 1) ≠ 0 ∨
          Symp.form e' (half j 0) ≠ 0 := by decide
    simpa [code, ← blk_gen] using key e he e' he'

theorem qwt_logX : qwt logX = 3 := by
  have hs : supp logX ⊆ {0} := fun g hg => by
    rw [mem_supp] at hg
    by_contra h
    simp only [Finset.mem_singleton] at h
    refine hg (funext fun u => ?_)
    rcases u with i | i <;> fin_cases i <;> simp [logX, h]
  have h0 : blk logX 0 = Symp.mk ![1, 1, 0] ![0, 1, 1] := by
    funext u; rcases u with i | i <;> fin_cases i <;> simp [logX]
  rw [qwt_eq_sum_of_subset hs, Finset.sum_singleton, h0]
  decide

/-- **The code of Table 9.3 has distance 3** (Gottesman, p. 147): every logical operator
outside the stabilizer acts on at least three qubits, and `X̄ = X Y Z` acts on three. -/
theorem distance_eq_three : code.DistGE 3 ∧ ¬code.DistGE 4 := by
  refine ⟨fun v hlog hv => ?_, fun h => ?_⟩
  · by_contra hlt
    exact hv (eq_zero_of_isLogical_of_qwt_le_two hlog (by omega) ▸ Submodule.zero_mem _)
  · have := h logX isLogical_logX
      (code.notMem_stabModule_of_polyForm_eq_one isLogical_logZ polyForm_logX_logZ)
    rw [qwt_logX] at this
    omega

/-- The terminator `M₀ = X X Z Y` on the first four qubits (Table 9.3): the first qubit is the
last qubit of block `-1`, the others are block `0`. -/
def M0 : Symp (Fin 3) F2[ℤ] := Symp.mk ![1, 0, 1 + delay (-1)] ![0, 1, 1]

/-- The terminator `M₀' = Z Z Y X` on the first four qubits (Table 9.3). -/
def M0' : Symp (Fin 3) F2[ℤ] := Symp.mk ![0, 1, 1] ![1, 1, delay (-1)]

theorem polyForm_M0_gen (j : Fin 2) : polyForm M0 (gen j) = ![delay (-2), 0] j := by
  fin_cases j <;>
    simp [gen, M0, polyForm, dotBar, Fin.sum_univ_three, ← delay_add, mul_add, add_mul,
      add_add_self_left, add_comm, add_left_comm]

theorem polyForm_M0'_gen (j : Fin 2) : polyForm M0' (gen j) = ![delay (-2), delay (-2)] j := by
  fin_cases j <;>
    simp [gen, M0', polyForm, dotBar, Fin.sum_univ_three, ← delay_add, mul_add,
      add_add_self_left, add_comm, add_left_comm]

theorem polyForm_M0_logX : polyForm M0 logX = delay (-1) := by
  simp [logX, M0, polyForm, dotBar, Fin.sum_univ_three, add_comm, add_left_comm]

theorem polyForm_M0_logZ : polyForm M0 logZ = delay (-1) := by
  simp [logZ, M0, polyForm, dotBar, Fin.sum_univ_three, add_comm, add_left_comm]

theorem polyForm_M0'_logX : polyForm M0' logX = 0 := by
  simp [logX, M0', polyForm, dotBar, Fin.sum_univ_three]

theorem polyForm_M0'_logZ : polyForm M0' logZ = delay (-1) := by
  simp [logZ, M0', polyForm, dotBar, Fin.sum_univ_three, add_comm, add_left_comm]

theorem polyForm_M0_M0' : polyForm M0 M0' = delay 1 := by
  simp [M0, M0', polyForm, dotBar, Fin.sum_univ_three, ← delay_add, add_mul,
    add_comm, add_left_comm]

theorem coeff_delay_neg {a k : ℤ} (ha : a < 0) (hk : 0 ≤ k) : (delay a).coeff k = 0 := by
  rw [coeff_delay, ite_eq_right (by omega)]

/-- **The terminators `M₀`, `M₀'` commute with the semi-infinite code** (Gottesman, Table 9.3):
with each other, with every shift `D^k M_j` and every logical operator `D^k X̄`, `D^k Z̄` for
`k ≥ 0`. -/
theorem pairing_M0 {k : ℤ} (hk : 0 ≤ k) :
    pairing M0 M0' = 0 ∧
    (∀ j, pairing M0 (delay k • gen j) = 0) ∧ (∀ j, pairing M0' (delay k • gen j) = 0) ∧
    pairing M0 (delay k • logX) = 0 ∧ pairing M0 (delay k • logZ) = 0 ∧
    pairing M0' (delay k • logX) = 0 ∧ pairing M0' (delay k • logZ) = 0 := by
  refine ⟨?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_⟩
  · have := coeff_polyForm M0 M0' 0
    rw [polyForm_M0_M0', coeff_delay, ite_eq_right (by omega), delay_zero, one_smul] at this
    exact this.symm
  · rw [← coeff_polyForm, polyForm_M0_gen]
    fin_cases j <;> simp [coeff_delay_neg (show (-2 : ℤ) < 0 by norm_num) hk]
  · rw [← coeff_polyForm, polyForm_M0'_gen]
    fin_cases j <;> simp [coeff_delay_neg (show (-2 : ℤ) < 0 by norm_num) hk]
  · rw [← coeff_polyForm, polyForm_M0_logX, coeff_delay_neg (by norm_num) hk]
  · rw [← coeff_polyForm, polyForm_M0_logZ, coeff_delay_neg (by norm_num) hk]
  · rw [← coeff_polyForm, polyForm_M0'_logX]; rfl
  · rw [← coeff_polyForm, polyForm_M0'_logZ, coeff_delay_neg (by norm_num) hk]

end Table93

end Convolutional
