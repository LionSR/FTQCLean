/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterChannels
import FTQCLean.FT.Decoding.SyndromeTransfer.PauliPairs
import FTQCLean.FT.Gadget.ShorTP

/-!
# Bounding whole local Kraus errors

For an exact Pauli fault mask on one side, sum coherently over all nonidentity labels
at marked locations. A bound on the resulting squared output norm gives a two-sided
cylinder bound by Cauchy–Schwarz. There is no factor counting the Pauli basis elements
of a multiqubit location. The identity label may be a designated scalar summand, with
the remaining labels spanning an arbitrary local remainder.
-/

open Finset Matrix LocationChannels
open scoped ComplexOrder Topology

namespace SyndromeTransfer

variable {Loc Lab J R N V : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Lab]
  [Fintype J] [Fintype R] [Fintype N]
  {x : (Loc → Lab) → R → N → ℂ} {H : Matrix N N ℂ} {A B : Loc → J → Lab → ℂ}
  {p q : ℝ}

/-- Total squared norm after summing all Kraus indices and outcomes. -/
noncomputable def energy (x : (Loc → Lab) → R → N → ℂ) (A : Loc → J → Lab → ℂ) : ℝ :=
  ∑ s, readout x A s

theorem energy_select_le (x : (Loc → Lab) → R → N → ℂ) (A : Loc → J → Lab → ℂ)
    (F : R → Prop) [DecidablePred F] : energy (select x F) A ≤ energy x A := by
  refine sum_le_sum fun s _ => ?_
  by_cases hs : F s
  · simp [readout, out_select, hs]
  · simpa [readout, out_select, hs] using readout_nonneg x A s

private theorem scale_contracts (hH : Contracts H) (u v : N → ℂ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * q * ‖star v ⬝ᵥ H *ᵥ u‖ ≤
      (q ^ 2 * (star u ⬝ᵥ u).re + p ^ 2 * (star v ⬝ᵥ v).re) / 2 := by
  have h := hH ((q : ℂ) • u) ((p : ℂ) • v)
  simp only [star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_of_nonneg hp, Complex.norm_of_nonneg hq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [mul_comm p q]
  simpa only [sq, mul_assoc] using h

/-- The geometric mean version of the Gram-form contraction bound. -/
theorem norm_form_gram_le_of_energy (hH : Contracts H) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : energy x A ≤ p ^ 2) (hb : energy x B ≤ q ^ 2) :
    ‖form x H (fun l => gram (A l) (B l))‖ ≤ p * q := by
  have haux (u v : ℝ) (hu : p < u) (hv : q < v) :
      ‖form x H (fun l => gram (A l) (B l))‖ ≤ u * v := by
    have hu0 := hp.trans_lt hu
    have hv0 := hq.trans_lt hv
    have hpos := mul_pos hu0 hv0
    apply le_of_mul_le_mul_left _ hpos
    rw [form_gram]
    calc
      _ ≤ u * v * ∑ j : Loc → J, ∑ s, ‖star (out x (fun l => B l (j l)) s) ⬝ᵥ
          H *ᵥ out x (fun l => A l (j l)) s‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (sum_le_sum fun _ _ => norm_sum_le _ _)) hpos.le
      _ ≤ (v ^ 2 * energy x A + u ^ 2 * energy x B) / 2 := by
        rw [sum_comm]
        unfold energy readout
        simp only [mul_sum, ← sum_add_distrib, sum_div]
        exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => scale_contracts hH _ _ hu0.le hv0.le
      _ ≤ (v ^ 2 * u ^ 2 + u ^ 2 * v ^ 2) / 2 := by
        have h₁ := ha.trans (pow_le_pow_left₀ hp hu.le 2)
        have h₂ := hb.trans (pow_le_pow_left₀ hq hv.le 2)
        gcongr
      _ = _ := by ring
  have ht : ContinuousWithinAt (fun t : ℝ => (p + t) * (q + t)) (Set.Ioi 0) 0 := by fun_prop
  have hh := ge_of_tendsto ht <| Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
    haux (p + t) (q + t) (lt_add_of_pos_right _ ht) (lt_add_of_pos_right _ ht)
  simpa only [add_zero] using hh

variable [Zero Lab] [DecidableEq Lab]

/-- Force the remainder on `T`, the scalar label on `S \ T` and the full channel elsewhere. -/
def mask (A : Loc → J → Lab → ℂ) (S T : Finset Loc) (l : Loc) (j : J) (y : Lab) : ℂ :=
  if l ∈ S then if (y ≠ 0 ↔ l ∈ T) then A l j y else 0 else A l j y

omit [Fintype Lab] [Fintype Loc] in
theorem gram_mask (A : Loc → J → Lab → ℂ) (S T U : Finset Loc) (l : Loc) (q : Lab × Lab) :
    gram (mask A S T l) (mask A S U l) q =
      if l ∈ S then block (A l) (l ∈ T) (l ∈ U) q else gram (A l) (A l) q := by
  by_cases hl : l ∈ S
  · by_cases h₁ : q.1 ≠ 0 ↔ l ∈ T <;> by_cases h₂ : q.2 ≠ 0 ↔ l ∈ U <;>
      simp only [gram, mask, block, hl, h₁, h₂, and_self, and_false, false_and, ite_true,
        ite_false, star_zero, zero_mul, mul_zero, sum_const_zero]
  · simp [mask, gram, hl]

/-- An energy estimate on each one-sided mask gives the full paired-path bound, including
unrestricted tests on the observed correction support. -/
theorem pairBound_of_energy [DecidableEq V] {η : ℝ}
    (hn : Normalized x A) (hη : 0 ≤ η)
    (hm : ∀ S, ∀ T ⊆ S, energy x (mask A S T) ≤ (η ^ #T) ^ 2)
    (near : V → Finset Loc) (C : R → Finset V) :
    PairBound near C x A η := by
  refine ⟨hn, fun H hH U T ht F => ?_⟩
  rw [seen_pairs] at ht ⊢
  let S := U.biUnion near
  have hl : T.toLeft ⊆ S := fun _ h => inl_mem_disjSum.1 (ht (mem_toLeft.1 h))
  have hr : T.toRight ⊆ S := fun _ h => inr_mem_disjSum.1 (ht (mem_toRight.1 h))
  change ‖∑ ω with (pairs near C).faults ω ∩ _ = T ∧ C ω.2.2 ∈ F, weight x H A ω‖ ≤ _
  rw [sum_weight_pattern ht (fun s => C s ∈ F)]
  have ha (R) (hs : R ⊆ S) :
      energy (select x fun s => C s ∈ F) (mask A S R) ≤ (η ^ #R) ^ 2 :=
    (energy_select_le _ _ _).trans (hm S R hs)
  have h := norm_form_gram_le_of_energy hH (pow_nonneg hη _) (pow_nonneg hη _)
    (ha _ hl) (ha _ hr)
  simp only [← pow_add, card_toLeft_add_card_toRight] at h
  simpa only [funext (gram_mask A S T.toLeft T.toRight _), S] using h

section Products

open scoped MatrixOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The ordered product of the selected operators. Index zero is the leftmost factor,
so the circuit acts from the last index down to zero on column vectors. -/
def ordered {A : Type} [Monoid A] {n : ℕ} (O : Fin n → J → A) (u : Fin n → J) : A :=
  (List.ofFn fun l => O l (u l)).prod

omit [DecidableEq Lab] [Zero Lab] in
/-- Multilinearity with fixed order. No commutation of overlapping gates is used. -/
theorem ordered_sum {A : Type} [Semiring A] [Algebra ℂ A] {n : ℕ} (O : Fin n → Lab → A)
    (a : Fin n → Lab → ℂ) :
    (List.ofFn fun l => ∑ y, a l y • O l y).prod =
      ∑ u : Fin n → Lab, (∏ l, a l (u l)) • ordered O u := by
  classical
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun l => O l.succ) (fun l => a l.succ),
      ← (Fin.consEquiv fun _ : Fin (n + 1) => Lab).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [Fin.consEquiv_apply, ordered, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
      Fin.cons_zero, Fin.cons_succ, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm _ (a 0 y)]

omit [DecidableEq I] in
/-- Congruence by any operator preserves the Loewner order. -/
theorem sandwich_le {E F : Matrix I I ℂ} (h : E ≤ F) (L : Matrix I I ℂ) :
    Lᴴ * E * L ≤ Lᴴ * F * L := by
  have hh := (nonneg_iff_posSemidef.1 (sub_nonneg.2 h)).conjTranspose_mul_mul_same L
  rwa [Matrix.mul_sub, Matrix.sub_mul, ← nonneg_iff_posSemidef, sub_nonneg] at hh

/-- A quantitative version of `FT.sum_conjTranspose_mul_prod_ofFn`. Each selected
instrument may lose norm or carry a prescribed scalar upper bound. -/
theorem ordered_le {n : ℕ} (O : Fin n → J → Matrix I I ℂ) (b : Fin n → ℝ)
    (hb : ∀ l, 0 ≤ b l) (hO : ∀ l, ∑ j, (O l j)ᴴ * O l j ≤ b l • 1) :
    ∑ u : Fin n → J, (ordered O u)ᴴ * ordered O u ≤ (∏ l, b l) • (1 : Matrix I I ℂ) := by
  classical
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    let F := fun l : Fin n => O l.succ
    let c := fun l : Fin n => b l.succ
    have hi := ih F c (fun l => hb l.succ) (fun l => hO l.succ)
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => J).sum_comp, Fintype.sum_prod_type,
      sum_comm, Fin.prod_univ_succ, mul_smul]
    refine le_trans ?_ (smul_le_smul_of_nonneg_left hi (hb 0))
    rw [Finset.smul_sum]
    refine sum_le_sum fun u _ => ?_
    have h := sandwich_le (hO 0) (ordered F u)
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h
    simpa only [F, ordered, Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero,
      Fin.cons_succ, conjTranspose_mul, Matrix.mul_assoc] using h

end Products

section Measure

open ClusterChannels
open scoped MatrixOrder Kronecker

variable [Fintype V] [DecidableEq V] {κ B : Type} [Fintype κ] [DecidableEq κ]
  [Fintype B] [DecidableEq B] {S : StabCode V} {M : κ → Pauli V}
  {C : (κ → F2) → Symp V F2} {ψ : (V → F2) × B → ℂ}
  {y : (Loc → Lab) → (κ → F2) → (V → F2) × B → ℂ}

omit [DecidableEq κ] in
/-- A complete output instrument preserves the total squared norm, including
the case of an arbitrary (possibly incomplete) preceding Kraus family. -/
theorem instrument_mass (D : κ → Matrix (V → F2) (V → F2) ℂ)
    (hsum : ∑ i, (D i)ᴴ * D i = 1) (K : J → Matrix (V → F2) (V → F2) ℂ)
    (ψ : (V → F2) × B → ℂ) :
    ∑ j, ∑ s, star (act (D s * K j) ψ) ⬝ᵥ act (D s * K j) ψ =
      star ψ ⬝ᵥ act (∑ j, (K j)ᴴ * K j) ψ := by
  have he : ∀ j, ∑ s, (D s * K j)ᴴ * (D s * K j) = (K j)ᴴ * K j := by
    intro j
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, hsum, Matrix.one_mul]
  have hsum : ∑ q : J × κ, (1 : ℂ) •
      ((D q.2 * K q.1)ᴴ * (D q.2 * K q.1)) = ∑ j, (K j)ᴴ * K j := by
    simp only [one_smul, Fintype.sum_prod_type, he]
  rw [← hsum, act_sum, dotProduct_sum, Fintype.sum_prod_type]
  simp only [star_act_dotProduct, one_smul]

omit [DecidableEq Lab] [Zero Lab] in
/-- The ideal measurement and correction preserve the sum of squared norms. -/
theorem mass_eq (hM : S.IsGeneratedBy M)
    {K : (Loc → J) → Matrix (V → F2) (V → F2) ℂ}
    (ho : ∀ j : Loc → J, ∀ s, out y (fun l => A l (j l)) s = act (correct M C s * K j) ψ) :
    ∑ j : Loc → J, ∑ s, star (out y (fun l => A l (j l)) s) ⬝ᵥ
        out y (fun l => A l (j l)) s = star ψ ⬝ᵥ act (∑ j, (K j)ᴴ * K j) ψ := by
  simp_rw [ho]
  exact instrument_mass _ (sum_correct hM.isHermitian hM.commute C) _ _

omit [DecidableEq Lab] [Zero Lab] in
theorem normalized_of_complete (hM : S.IsGeneratedBy M) (hψ : star ψ ⬝ᵥ ψ = 1)
    {K : (Loc → J) → Matrix (V → F2) (V → F2) ℂ}
    (ho : ∀ j : Loc → J, ∀ s, out y (fun l => A l (j l)) s = act (correct M C s * K j) ψ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) : Normalized y A := by
  rw [Normalized, mass_eq hM ho, hK, act, one_kronecker_one, one_mulVec, hψ]

omit [DecidableEq Lab] [Zero Lab] in
/-- A Loewner bound on the input instrument implies the same energy bound on a joint
state with an arbitrary finite reference. -/
theorem energy_le_of_sum_le (hM : S.IsGeneratedBy M) (hψ : star ψ ⬝ᵥ ψ = 1)
    {K : (Loc → J) → Matrix (V → F2) (V → F2) ℂ}
    (ho : ∀ j : Loc → J, ∀ s, out y (fun l => A l (j l)) s = act (correct M C s * K j) ψ)
    (hK : ∑ j, (K j)ᴴ * K j ≤ p • (1 : Matrix (V → F2) (V → F2) ℂ)) :
    energy y A ≤ p := by
  let L := ∑ j, (K j)ᴴ * K j
  have hs : (p • (1 : Matrix (V → F2) (V → F2) ℂ) - L).PosSemidef :=
    nonneg_iff_posSemidef.1 (sub_nonneg.2 hK)
  have ht := (hs.kronecker (PosSemidef.one (n := B))).dotProduct_mulVec_nonneg ψ
  have hdist : (p • (1 : Matrix (V → F2) (V → F2) ℂ) - L) ⊗ₖ (1 : Matrix B B ℂ) =
      p • 1 - L ⊗ₖ (1 : Matrix B B ℂ) := by
    rw [sub_eq_add_neg, add_kronecker, smul_kronecker, one_kronecker_one, sub_eq_add_neg]
    congr 1
    ext i j
    simp [kroneckerMap_apply]
  rw [hdist, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hψ] at ht
  have ht' := (Complex.nonneg_iff.1 ht).1
  rw [Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re] at ht'
  unfold energy readout
  rw [sum_comm]
  simp only [← Complex.re_sum]
  rw [mass_eq hM ho]
  exact sub_nonneg.1 ht'

end Measure

end SyndromeTransfer
