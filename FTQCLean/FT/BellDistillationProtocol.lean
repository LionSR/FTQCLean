/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.Iceberg
import FTQCLean.FT.ConcatenatedBellDistillation
import FTQCLean.Quantum.EntanglementDistillation

/-!
# Quantum Bell-pair error-detecting distillation protocol and stochastic dominance

Models the quantum error-detecting Bell-pair distillation protocol of arXiv:2408.15936
(C. A. Pattison et al., *Fast quantum interconnects via constant-rate entanglement distillation*,
Def. `defn:ed-distillation`, Prop. `prop:ed-distillation-error-rate`, Prop. `prop:ed-overhead`,
Thm. `thm:constant-overhead`, and App. A stochastic dominance) directly on Bell-diagonal quantum
states using the `[[2m, 2m - 2, 2]]` iceberg CSS code (`Zoo.Iceberg.code m`) and the bilateral
syndrome-measurement formalism of `FTQCLean.Quantum.EntanglementDistillation`.

## Main results

1. **Subset and `ℕ`-valued stochastic dominance (App. A):**
   * `BellDistillation.prodBern_stochDom_of_le`: independent Bernoulli products are monotone in
     coordinatewise probabilities under every monotone subset functional.
   * `BellDistillation.StochDomNat.tsum_mul_le`, `expectation_le`: monotone expectations preserve
     `ℕ`-valued stochastic dominance.
   * `BellDistillation.attemptProb_stochDomNat`, `StochDomNat.conv`, `StochDomNat.iterConv`,
     `StochDomNat.compound`: geometric-retry monotonicity and closure under discrete convolution
     and compound random sums (retry trees).
2. **Quantum `[[2m, 2m - 2, 2]]` iceberg distillation round (Def. `defn:ed-distillation`):**
   * `BellDistillation.edGenerators_isGeneratedBy`: `X^{⊗ 2m}` and `Z^{⊗ 2m}` generate
     `Zoo.Iceberg.code m`.
   * `BellDistillation.unencodeMat_mem_unitaryGroup`, `unencodeMat_kronecker_bellDiag`,
     `unencode_edPostSelState`: explicit bilateral CNOT unencoding unitary `U ⊗ U` mapping the
     bilateral post-selected state onto `2m - 2` logical output Bell pairs and `2` syndrome pairs
     fixed to zero.
   * `BellDistillation.edOutMass_zero_eq_sum_mem_hat`, `edCondErrProb_le`: exact ideal output
     fidelity and general Bell-diagonal error-detection bound.
   * `BellDistillation.ed_round_bounds_of_prod`: derives acceptance `≥ (1 - r)^{2m}`, block and
     single-pair conditional infidelity `≤ probAtLeastTwo r (2m) / (1 - r)^{2m} ≤ (2mr/(1-r))²`,
     and expected single-round overhead `≤ (3·2mr + 1)·2m/(2m - 2)` directly from the quantum
     protocol on independent noisy Bell pairs (Props. `prop:ed-distillation-error-rate`,
     `prop:ed-overhead`).
3. **Unconditional concatenated constant-overhead protocol (Thm. `thm:constant-overhead`):**
   * `BellDistillation.concat_levelError_le`, `concat_blockErr_le`: discharges the `hrec`
     hypothesis of `BellDistillation.levelError_le` for the actual recursive quantum protocol
     (`n_ℓ = (2ℓ)²`), proving doubly exponential decay `≤ (544 p₀)^{2^ℓ}/34` for both single-pair
     and full-block infidelities.
   * `BellDistillation.concat_overhead_le_three`, `concat_yield_ge_one_third`: unconditional
     expected Bell-pair overhead `≤ 3` and yield `≥ 1/3` uniformly in `ℓ`.
   * `BellDistillation.concat_retry_stochDom`: per-level stochastic dominance of the true quantum
     retry distribution.
-/

open Finset Matrix Real
open scoped Kronecker

namespace BellDistillation

/-! ## Part 1: Error-support stochastic dominance -/

section SubsetStochDom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product Bernoulli distribution on subsets of `ι` with site rates `r : ι → ℝ`. -/
def prodBern (r : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i))

theorem prodBern_nonneg {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (S : Finset ι) :
    0 ≤ prodBern r S :=
  mul_nonneg (prod_nonneg fun i _ => hr0 i) (prod_nonneg fun i _ => sub_nonneg.2 (hr1 i))

theorem prodBern_const (p : ℝ) (n : ℕ) (S : Finset (Fin n)) :
    prodBern (fun _ => p) S = errProb p n S := by
  simp only [prodBern, errProb, prod_const, card_compl, Fintype.card_fin]

private theorem sum_prodBern_update_le {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (j : ι) {q : ℝ} (hjq : r j ≤ q) {f : Finset ι → ℝ} (hf : Monotone f) :
    ∑ S : Finset ι, f S * prodBern r S ≤
      ∑ S : Finset ι, f S * prodBern (Function.update r j q) S := by
  let rest (S : Finset ι) : ℝ :=
    (∏ i ∈ S.erase j, r i) * (∏ i ∈ Sᶜ.erase j, (1 - r i))
  have hrest_nn : ∀ S : Finset ι, 0 ≤ rest S := fun S =>
    mul_nonneg (prod_nonneg fun i _ => hr0 i) (prod_nonneg fun i _ => sub_nonneg.2 (hr1 i))
  let Fout : Finset (Finset ι) := univ.filter fun S => j ∉ S
  let Fin_ : Finset (Finset ι) := univ.filter fun S => j ∈ S
  have hsplit : ∀ (p : ℝ),
      ∑ S : Finset ι, f S * prodBern (Function.update r j p) S =
        ∑ S ∈ Fout, ((1 - p) * f S + p * f (insert j S)) * rest S := by
    intro p
    have hpart : (univ : Finset (Finset ι)) = Fout ∪ Fin_ := by
      ext S
      simp only [mem_univ, mem_union, mem_filter, true_and, true_iff, Fout, Fin_]
      tauto
    have hdisj : Disjoint Fout Fin_ := by
      rw [disjoint_filter]; intro S _ h1 h2; exact h1 h2
    calc ∑ S : Finset ι, f S * prodBern (Function.update r j p) S
        = (∑ S ∈ Fout, f S * prodBern (Function.update r j p) S) +
            ∑ S ∈ Fin_, f S * prodBern (Function.update r j p) S := by
          conv_lhs => rw [hpart]
          exact sum_union hdisj
      _ = (∑ S ∈ Fout, f S * prodBern (Function.update r j p) S) +
            ∑ S ∈ Fout, f (insert j S) * prodBern (Function.update r j p) (insert j S) := by
          congr 1
          refine sum_nbij (fun S => S.erase j) ?_ ?_ ?_ ?_
          · intro S _; simp [Fout]
          · intro S₁ h₁ S₂ h₂ heq
            have hj₁ : j ∈ S₁ := (mem_filter.1 h₁).2
            have hj₂ : j ∈ S₂ := (mem_filter.1 h₂).2
            dsimp only at heq
            rw [← insert_erase hj₁, ← insert_erase hj₂, heq]
          · intro S hS
            have hj : j ∉ S := (mem_filter.1 hS).2
            exact ⟨insert j S, mem_filter.2 ⟨mem_univ _, mem_insert_self j S⟩, erase_insert hj⟩
          · intro S hS
            rw [insert_erase (mem_filter.1 hS).2]
      _ = ∑ S ∈ Fout, ((1 - p) * f S + p * f (insert j S)) * rest S := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun S hS => ?_
          have hj : j ∉ S := (mem_filter.1 hS).2
          have hjc : j ∈ Sᶜ := mem_compl.2 hj
          have hprod_out : prodBern (Function.update r j p) S = (1 - p) * rest S := by
            unfold prodBern rest
            have h1 : ∏ i ∈ S, Function.update r j p i = ∏ i ∈ S.erase j, r i := by
              rw [erase_eq_of_notMem hj]
              exact prod_congr rfl fun i hi =>
                Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
            have h2 : ∏ i ∈ Sᶜ, (1 - Function.update r j p i) =
                (1 - p) * ∏ i ∈ Sᶜ.erase j, (1 - r i) := by
              rw [← mul_prod_erase _ _ hjc, Function.update_self]
              congr 1
              exact prod_congr rfl fun i hi => by
                rw [Function.update_of_ne (ne_of_mem_erase hi)]
            rw [h1, h2]; ring
          have hprod_in : prodBern (Function.update r j p) (insert j S) = p * rest S := by
            unfold prodBern rest
            have h1 : ∏ i ∈ insert j S, Function.update r j p i = p * ∏ i ∈ S.erase j, r i := by
              rw [prod_insert hj, Function.update_self, erase_eq_of_notMem hj]
              congr 1
              exact prod_congr rfl fun i hi =>
                Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
            have h2 : ∏ i ∈ (insert j S)ᶜ, (1 - Function.update r j p i) =
                ∏ i ∈ Sᶜ.erase j, (1 - r i) := by
              have hc : (insert j S)ᶜ = Sᶜ.erase j := by
                ext i; simp
              rw [hc]
              exact prod_congr rfl fun i hi => by
                rw [Function.update_of_ne (ne_of_mem_erase hi)]
            rw [h1, h2]; ring
          rw [hprod_out, hprod_in]; ring
  have h0 : Function.update r j (r j) = r := Function.update_eq_self j r
  have hlhs : ∑ S : Finset ι, f S * prodBern r S =
      ∑ S ∈ Fout, ((1 - r j) * f S + r j * f (insert j S)) * rest S := by
    have h := hsplit (r j)
    rwa [h0] at h
  rw [hlhs, hsplit q]
  refine sum_le_sum fun S _ => ?_
  have hmono : f S ≤ f (insert j S) := hf (subset_insert j S)
  have hdiff : 0 ≤ (q - r j) * (f (insert j S) - f S) :=
    mul_nonneg (sub_nonneg.2 hjq) (sub_nonneg.2 hmono)
  have hlin : (1 - r j) * f S + r j * f (insert j S) ≤ (1 - q) * f S + q * f (insert j S) := by
    linarith
  exact mul_le_mul_of_nonneg_right hlin (hrest_nn S)

/-- **Subset stochastic dominance for independent Bernoulli vectors** (App. A of
arXiv:2408.15936): raising site probabilities coordinatewise increases the expectation of every
monotone subset functional. -/
theorem prodBern_stochDom_of_le {r₁ r₂ : ι → ℝ} (hr₁ : ∀ i, 0 ≤ r₁ i) (hr₂ : ∀ i, r₂ i ≤ 1)
    (hle : ∀ i, r₁ i ≤ r₂ i) {f : Finset ι → ℝ} (hf : Monotone f) :
    ∑ S : Finset ι, f S * prodBern r₁ S ≤ ∑ S : Finset ι, f S * prodBern r₂ S := by
  classical
  have hmix : ∀ s : Finset ι,
      ∑ S : Finset ι, f S * prodBern r₁ S ≤
        ∑ S : Finset ι, f S * prodBern (fun i => if i ∈ s then r₂ i else r₁ i) S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      refine ih.trans ?_
      let r := fun i => if i ∈ s then r₂ i else r₁ i
      have hr0 : ∀ i, 0 ≤ r i := fun i => by
        dsimp [r]; split_ifs
        · exact (hr₁ i).trans (hle i)
        · exact hr₁ i
      have hr1 : ∀ i, r i ≤ 1 := fun i => by
        dsimp [r]; split_ifs
        · exact hr₂ i
        · exact (hle i).trans (hr₂ i)
      have hjr : r j ≤ r₂ j := by simp [r, hj, hle j]
      have hupd : Function.update r j (r₂ j) = fun i => if i ∈ insert j s then r₂ i else r₁ i := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi, r]
      rw [← hupd]
      exact sum_prodBern_update_le hr0 hr1 j hjr hf
  simpa using hmix univ

omit [DecidableEq ι] in
/-- The support (set of faulty Bell pairs) of a symplectic Pauli label `v`. -/
def errorSupp (v : Symp ι F2) : Finset ι :=
  univ.filter fun i => Symp.x v i ≠ 0 ∨ Symp.z v i ≠ 0

omit [DecidableEq ι] in
theorem errorSupp_eq_empty_iff (v : Symp ι F2) : errorSupp v = ∅ ↔ v = 0 := by
  constructor
  · intro h
    apply Symp.ext_xz <;> funext i
    · by_contra hx
      have : i ∈ errorSupp v := mem_filter.2 ⟨mem_univ i, Or.inl hx⟩
      rw [h] at this; exact notMem_empty i this
    · by_contra hz
      have : i ∈ errorSupp v := mem_filter.2 ⟨mem_univ i, Or.inr hz⟩
      rw [h] at this; exact notMem_empty i this
  · rintro rfl
    ext i; simp [errorSupp]

omit [DecidableEq ι] in
/-- Product Bell-diagonal distribution on `ι` independent Bell pairs with marginal single-pair
distributions `q i : F2 × F2 → ℝ`. -/
def pauliProdDist (q : ι → F2 × F2 → ℝ) (v : Symp ι F2) : ℝ :=
  ∏ i, q i (Symp.x v i, Symp.z v i)

omit [DecidableEq ι] in
theorem pauliProdDist_nonneg {q : ι → F2 × F2 → ℝ} (hq : ∀ i e, 0 ≤ q i e) (v : Symp ι F2) :
    0 ≤ pauliProdDist q v :=
  prod_nonneg fun i _ => hq i _

omit [DecidableEq ι] in
theorem pauliProdDist_zero (q : ι → F2 × F2 → ℝ) :
    pauliProdDist q 0 = ∏ i, q i (0, 0) :=
  rfl

/-- Pushing a product Bell-diagonal distribution forward along `errorSupp` gives the product
Bernoulli distribution with site error rates `1 - q i (0, 0)`. -/
theorem sum_pauliProdDist_errorSupp {q : ι → F2 × F2 → ℝ}
    (hsum : ∀ i, ∑ e : F2 × F2, q i e = 1) (f : Finset ι → ℝ) :
    ∑ v : Symp ι F2, f (errorSupp v) * pauliProdDist q v =
      ∑ S : Finset ι, f S * prodBern (fun i => 1 - q i (0, 0)) S := by
  classical
  have hfib : ∀ S : Finset ι,
      ∑ v ∈ univ.filter (fun v : Symp ι F2 => errorSupp v = S), pauliProdDist q v =
        prodBern (fun i => 1 - q i (0, 0)) S := by
    intro S
    let w : ι → F2 × F2 → ℝ := fun i e =>
      if i ∈ S then (if e ≠ (0, 0) then q i e else 0)
      else (if e = (0, 0) then q i e else 0)
    have hprod_sum : ∏ i : ι, ∑ e : F2 × F2, w i e =
        ∑ g : ι → F2 × F2, ∏ i, w i (g i) :=
      Fintype.prod_sum w
    have hlhs : ∏ i : ι, ∑ e : F2 × F2, w i e = prodBern (fun i => 1 - q i (0, 0)) S := by
      unfold prodBern
      rw [← prod_mul_prod_compl S (fun i => ∑ e : F2 × F2, w i e)]
      congr 1
      · refine prod_congr rfl fun i hi => ?_
        have h1 : ∑ e : F2 × F2, w i e = (∑ e : F2 × F2, q i e) - q i (0, 0) := by
          have : ∑ e : F2 × F2, q i e =
              q i (0, 0) + ∑ e : F2 × F2, if e ≠ (0, 0) then q i e else 0 := by
            rw [← sum_filter, ← add_sum_erase _ _ (mem_univ ((0 : F2), (0 : F2)))]
            congr 1
          have hw : ∀ e : F2 × F2, w i e = if e ≠ (0, 0) then q i e else 0 := fun e => by
            simp [w, hi]
          simp_rw [hw]; linarith
        rw [h1, hsum i]
      · refine prod_congr rfl fun i hi => ?_
        have hi' : i ∉ S := mem_compl.1 hi
        have hw : ∀ e : F2 × F2, w i e = if e = (0, 0) then q i e else 0 := fun e => by
          simp [w, hi']
        simp [hw]
    rw [← hlhs, hprod_sum]
    let eSymp : Symp ι F2 ≃ (ι → F2 × F2) :=
      { toFun := fun v i => (Symp.x v i, Symp.z v i)
        invFun := fun g => Symp.mk (fun i => (g i).1) (fun i => (g i).2)
        left_inv := fun v => Symp.ext_xz rfl rfl
        right_inv := fun g => by funext i; rfl }
    rw [← eSymp.sum_comp, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hS : errorSupp v = S
    · rw [ite_eq_left hS]
      unfold pauliProdDist
      refine prod_congr rfl fun i _ => ?_
      have hmem : i ∈ S ↔ (Symp.x v i, Symp.z v i) ≠ (0, 0) := by
        rw [← hS, errorSupp, mem_filter]
        simp only [mem_univ, true_and, ne_eq, Prod.mk.injEq, not_and_or]
      change q i (Symp.x v i, Symp.z v i) = w i (Symp.x v i, Symp.z v i)
      dsimp only [w]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left (hmem.1 hi)]
      · rw [ite_eq_right hi, ite_eq_left (not_not.1 (mt hmem.2 hi))]
    · rw [ite_eq_right hS]
      have hex : ∃ i, (i ∈ S ∧ (Symp.x v i, Symp.z v i) = (0, 0)) ∨
          (i ∉ S ∧ (Symp.x v i, Symp.z v i) ≠ (0, 0)) := by
        by_contra! hall
        apply hS
        ext i
        rw [errorSupp, mem_filter]
        obtain ⟨h1, h2⟩ := hall i
        simp only [mem_univ, true_and]
        constructor
        · intro hne
          by_contra hi
          exact hne.elim (fun hx => hx (congrArg Prod.fst (h2 hi)))
            (fun hz => hz (congrArg Prod.snd (h2 hi)))
        · intro hi
          have hne := h1 hi
          by_contra h0
          rw [not_or, not_ne_iff, not_ne_iff] at h0
          exact hne (Prod.ext h0.1 h0.2)
      obtain ⟨i, hi⟩ := hex
      symm
      refine prod_eq_zero (mem_univ i) ?_
      change w i (Symp.x v i, Symp.z v i) = 0
      dsimp only [w]
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, ite_eq_right (not_not.2 h2)]
      · rw [ite_eq_right h1, ite_eq_right h2]
  have hpart : ∑ v : Symp ι F2, f (errorSupp v) * pauliProdDist q v =
      ∑ S : Finset ι, ∑ v ∈ univ.filter (fun v : Symp ι F2 => errorSupp v = S),
        f (errorSupp v) * pauliProdDist q v := by
    rw [← sum_fiberwise_of_maps_to (g := errorSupp) (t := univ) (fun _ _ => mem_univ _)]
  rw [hpart]
  refine sum_congr rfl fun S _ => ?_
  rw [← hfib S, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.1 hv).2]

theorem sum_pauliProdDist {q : ι → F2 × F2 → ℝ} (hsum : ∀ i, ∑ e : F2 × F2, q i e = 1) :
    ∑ v : Symp ι F2, pauliProdDist q v = 1 := by
  have h := sum_pauliProdDist_errorSupp hsum (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  have hpa := Fintype.prod_add (fun i : ι => 1 - q i (0, 0)) (fun i : ι => q i (0, 0))
  simp only [sub_add_cancel, prod_const_one] at hpa
  conv_rhs => rw [hpa]
  refine sum_congr rfl fun S _ => ?_
  unfold prodBern
  congr 1
  exact prod_congr rfl fun i _ => sub_sub_cancel 1 (q i (0, 0))

end SubsetStochDom

/-! ## Part 2: Natural-number stochastic dominance (App. A of arXiv:2408.15936) -/

section StochDomNat

/-- A probability mass function on `ℕ`. -/
structure NatPMF (μ : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ μ k
  hasSum : HasSum μ 1

theorem NatPMF.summable {μ : ℕ → ℝ} (h : NatPMF μ) : Summable μ :=
  h.hasSum.summable

/-- Upper tail probability `Pr[X ≥ m]` of a distribution `μ` on `ℕ`. -/
noncomputable def tailProb (μ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, if m ≤ k then μ k else 0

theorem tailProb_zero {μ : ℕ → ℝ} (h : NatPMF μ) : tailProb μ 0 = 1 := by
  simp [tailProb, h.hasSum.tsum_eq]

theorem tailProb_nonneg {μ : ℕ → ℝ} (h : NatPMF μ) (m : ℕ) : 0 ≤ tailProb μ m :=
  tsum_nonneg fun k => by split_ifs <;> [exact h.nonneg k; exact le_rfl]

theorem tailProb_le_one {μ : ℕ → ℝ} (h : NatPMF μ) (m : ℕ) : tailProb μ m ≤ 1 := by
  rw [← h.hasSum.tsum_eq]
  refine (h.summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact h.nonneg k; exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact h.nonneg k])).tsum_le_tsum
    (fun k => by split_ifs <;> [exact le_rfl; exact h.nonneg k]) h.summable

theorem tailProb_anti {μ : ℕ → ℝ} (h : NatPMF μ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    tailProb μ m₂ ≤ tailProb μ m₁ := by
  have hs : ∀ m, Summable (fun k => if m ≤ k then μ k else 0) := fun m =>
    h.summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact h.nonneg k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact h.nonneg k])
  refine (hs m₂).tsum_le_tsum (fun k => ?_) (hs m₁)
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hm.trans h2) h1
  · exact h.nonneg k
  · exact le_rfl

/-- Stochastic dominance `X ⪯ Y` on `ℕ`: `Pr[X ≥ m] ≤ Pr[Y ≥ m]` for every `m : ℕ`
(arXiv:2408.15936, App. A). -/
def StochDomNat (μ ν : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, tailProb μ m ≤ tailProb ν m

theorem StochDomNat.refl (μ : ℕ → ℝ) : StochDomNat μ μ :=
  fun _ => le_rfl

theorem StochDomNat.trans {μ ν ρ : ℕ → ℝ} (h₁ : StochDomNat μ ν) (h₂ : StochDomNat ν ρ) :
    StochDomNat μ ρ :=
  fun m => (h₁ m).trans (h₂ m)

private theorem abel_monotone {f : ℕ → ℝ} (k : ℕ) :
    f k = f 0 + ∑ m ∈ range k, (f (m + 1) - f m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ]; linarith

private theorem hasSum_abel_row {μ : ℕ → ℝ} {f : ℕ → ℝ} (k : ℕ) :
    HasSum (fun m : ℕ => if m + 1 ≤ k then (f (m + 1) - f m) * μ k else 0)
      ((f k - f 0) * μ k) := by
  have hfin : ∑ m ∈ range k, (if m + 1 ≤ k then (f (m + 1) - f m) * μ k else 0) =
      (f k - f 0) * μ k := by
    have hsub : ∑ m ∈ range k, (if m + 1 ≤ k then (f (m + 1) - f m) * μ k else 0) =
        (∑ m ∈ range k, (f (m + 1) - f m)) * μ k := by
      rw [sum_mul]
      refine sum_congr rfl fun m hm => ?_
      exact ite_eq_left (by have := mem_range.1 hm; omega)
    rw [hsub,
      show ∑ m ∈ range k, (f (m + 1) - f m) = f k - f 0 by linarith [abel_monotone (f := f) k]]
  rw [← hfin]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  exact ite_eq_right (by rw [mem_range] at hm; omega)

private theorem tsum_mul_eq_tailProb {μ : ℕ → ℝ} (hμ : NatPMF μ) {f : ℕ → ℝ} (hf : Monotone f)
    (hs : Summable fun k => f k * μ k) :
    ∑' k, f k * μ k = f 0 + ∑' m, (f (m + 1) - f m) * tailProb μ (m + 1) := by
  have hdiff_nn : ∀ m, 0 ≤ f (m + 1) - f m := fun m => sub_nonneg.2 (hf (Nat.le_succ m))
  let g : ℕ → ℕ → ℝ := fun k m => if m + 1 ≤ k then (f (m + 1) - f m) * μ k else 0
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry g p := fun p => by
    dsimp [g, Function.uncurry]; split_ifs
    · exact mul_nonneg (hdiff_nn p.2) (hμ.nonneg p.1)
    · exact le_rfl
  have hs_sub : Summable fun k => (f k - f 0) * μ k := by
    simpa only [sub_mul] using hs.sub (hμ.summable.mul_left _)
  have hg_sum : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg hg_nn).2 ⟨fun k => (hasSum_abel_row (μ := μ) (f := f) k).summable, by
      convert hs_sub using 1
      funext k
      exact (hasSum_abel_row (μ := μ) (f := f) k).tsum_eq⟩
  have hcomm := hg_sum.tsum_comm
  have hlhs : ∑' k, ∑' m, g k m = (∑' k, f k * μ k) - f 0 := by
    have hrow_eq : ∀ k, (∑' m, g k m) = f k * μ k - f 0 * μ k := fun k => by
      have h1 := (hasSum_abel_row (μ := μ) (f := f) k).tsum_eq
      change (∑' m, g k m) = (f k - f 0) * μ k at h1
      linarith
    simp_rw [hrow_eq]
    rw [Summable.tsum_sub hs (hμ.summable.mul_left _), tsum_mul_left, hμ.hasSum.tsum_eq, mul_one]
  have hrhs : ∑' m, ∑' k, g k m = ∑' m, (f (m + 1) - f m) * tailProb μ (m + 1) := by
    refine tsum_congr fun m => ?_
    unfold tailProb
    rw [← tsum_mul_left]
    refine tsum_congr fun k => by dsimp [g]; split_ifs <;> ring
  linarith [hcomm, hlhs, hrhs]

/-- **Monotone expectations respect `ℕ`-valued stochastic dominance** (App. A of arXiv:2408.15936):
if `X ⪯ Y` and `f` is monotone with finite `E[f(Y)]`, then `E[f(X)] ≤ E[f(Y)]`. -/
theorem StochDomNat.tsum_mul_le {μ ν : ℕ → ℝ} (hμ : NatPMF μ) (hν : NatPMF ν)
    (hdom : StochDomNat μ ν) {f : ℕ → ℝ} (hf : Monotone f)
    (hsν : Summable fun k => f k * ν k) :
    ∑' k, f k * μ k ≤ ∑' k, f k * ν k := by
  have hdiff_nn : ∀ m, 0 ≤ f (m + 1) - f m := fun m => sub_nonneg.2 (hf (Nat.le_succ m))
  have hs_tail_ν : Summable fun m => (f (m + 1) - f m) * tailProb ν (m + 1) := by
    let g : ℕ × ℕ → ℝ := fun p => if p.2 + 1 ≤ p.1 then (f (p.2 + 1) - f p.2) * ν p.1 else 0
    have hg_nn : ∀ p, 0 ≤ g p := fun p => by
      dsimp [g]; split_ifs
      · exact mul_nonneg (hdiff_nn p.2) (hν.nonneg p.1)
      · exact le_rfl
    have hs_sub : Summable fun k => (f k - f 0) * ν k := by
      simpa only [sub_mul] using hsν.sub (hν.summable.mul_left _)
    have hg_sum : Summable g :=
      (summable_prod_of_nonneg hg_nn).2
        ⟨fun k => (hasSum_abel_row (μ := ν) (f := f) k).summable, by
          simpa only [g, fun k => (hasSum_abel_row (μ := ν) (f := f) k).tsum_eq] using hs_sub⟩
    have hswap := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => g p.swap)
      (fun p => hg_nn p.swap)).1 (hg_sum.comp_injective Prod.swap_injective)
    convert hswap.2 using 1
    funext m
    unfold tailProb
    rw [← tsum_mul_left]
    refine tsum_congr fun k => by dsimp [g]; split_ifs <;> ring
  have hs_tail_μ : Summable fun m => (f (m + 1) - f m) * tailProb μ (m + 1) :=
    hs_tail_ν.of_nonneg_of_le
      (fun m => mul_nonneg (hdiff_nn m) (tailProb_nonneg hμ _))
      (fun m => mul_le_mul_of_nonneg_left (hdom (m + 1)) (hdiff_nn m))
  have hsμ : Summable fun k => f k * μ k := by
    let g : ℕ × ℕ → ℝ := fun p => if p.1 + 1 ≤ p.2 then (f (p.1 + 1) - f p.1) * μ p.2 else 0
    have hg_nn : ∀ p, 0 ≤ g p := fun p => by
      dsimp [g]; split_ifs
      · exact mul_nonneg (hdiff_nn p.1) (hμ.nonneg p.2)
      · exact le_rfl
    have hcol : ∀ m, HasSum (fun k => g (m, k)) ((f (m + 1) - f m) * tailProb μ (m + 1)) := by
      intro m
      have hs1 : Summable (fun k => if m + 1 ≤ k then μ k else 0) :=
        hμ.summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact hμ.nonneg k; exact le_rfl])
          (fun k => by split_ifs <;> [exact le_rfl; exact hμ.nonneg k])
      unfold tailProb
      convert hs1.hasSum.mul_left (f (m + 1) - f m) using 1
      funext k; dsimp [g]; split_ifs <;> ring
    have hg_sum : Summable g :=
      (summable_prod_of_nonneg hg_nn).2 ⟨fun m => (hcol m).summable, by
        simpa only [fun m => (hcol m).tsum_eq] using hs_tail_μ⟩
    have hswap := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => g p.swap)
      (fun p => hg_nn p.swap)).1 (hg_sum.comp_injective Prod.swap_injective)
    have hsub : Summable fun k => (f k - f 0) * μ k := by
      convert hswap.2 using 1
      funext k
      exact (hasSum_abel_row (μ := μ) (f := f) k).tsum_eq.symm
    simpa only [sub_mul, sub_add_cancel] using hsub.add (hμ.summable.mul_left (f 0))
  rw [tsum_mul_eq_tailProb hμ hf hsμ, tsum_mul_eq_tailProb hν hf hsν]
  refine add_le_add le_rfl (hs_tail_μ.tsum_le_tsum (fun m => ?_) hs_tail_ν)
  exact mul_le_mul_of_nonneg_left (hdom (m + 1)) (hdiff_nn m)

/-- Expectation monotonicity under `ℕ`-valued stochastic dominance. -/
theorem StochDomNat.expectation_le {μ ν : ℕ → ℝ} (hμ : NatPMF μ) (hν : NatPMF ν)
    (hdom : StochDomNat μ ν) (hsν : Summable fun k : ℕ => (k : ℝ) * ν k) :
    ∑' k : ℕ, (k : ℝ) * μ k ≤ ∑' k : ℕ, (k : ℝ) * ν k :=
  hdom.tsum_mul_le hμ hν Nat.mono_cast hsν

/-- The geometric retry distribution (`attemptProb pf`) is a `NatPMF` for `pf ∈ [0, 1)`. -/
theorem natPMF_attemptProb {pf : ℝ} (h0 : 0 ≤ pf) (h1 : pf < 1) : NatPMF (attemptProb pf) where
  nonneg k := mul_nonneg (pow_nonneg h0 k) (sub_nonneg.2 h1.le)
  hasSum := by
    have h := (hasSum_geometric_of_lt_one h0 h1).mul_right (1 - pf)
    have h1p : 1 - pf ≠ 0 := by linarith
    have hval : (1 - pf)⁻¹ * (1 - pf) = 1 := inv_mul_cancel₀ h1p
    rw [hval] at h
    exact h

/-- **Geometric retry stochastic dominance** (App. A of arXiv:2408.15936): a higher failure
probability stochastically dominates a lower one. -/
theorem attemptProb_stochDomNat {pf qf : ℝ} (hp0 : 0 ≤ pf) (hpq : pf ≤ qf) (hq1 : qf < 1) :
    StochDomNat (attemptProb pf) (attemptProb qf) := by
  intro m
  have hp1 : pf < 1 := hpq.trans_lt hq1
  have hq0 : 0 ≤ qf := hp0.trans hpq
  have htail : ∀ (r : ℝ), 0 ≤ r → r < 1 → tailProb (attemptProb r) m = r ^ m := by
    intro r hr0 hr1
    unfold tailProb
    have h1 := attemptTail_eq hr0 hr1 (m := m + 1) (by omega)
    simpa [attemptTail] using h1
  rw [htail pf hp0 hp1, htail qf hq0 hq1]
  exact pow_le_pow_left₀ hp0 hpq m

/-- Point mass at `0` on `ℕ`. -/
def diracZero (k : ℕ) : ℝ := if k = 0 then 1 else 0

theorem natPMF_diracZero : NatPMF diracZero where
  nonneg k := by unfold diracZero; split_ifs <;> norm_num
  hasSum := hasSum_ite_eq (0 : ℕ) (1 : ℝ)

/-- Discrete convolution of two `ℕ`-valued PMFs (distribution of `X + Y` for independent `X, Y`). -/
def pmfConv (μ ν : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), μ i * ν (k - i)

private theorem hasSum_shift_tail {ν : ℕ → ℝ} (hν : NatPMF ν) (i m : ℕ) :
    HasSum (fun k => if m ≤ k ∧ i ≤ k then ν (k - i) else 0) (tailProb ν (m - i)) := by
  have h0 : ∑ k ∈ range i, (if m ≤ k ∧ i ≤ k then ν (k - i) else 0) = 0 :=
    sum_eq_zero fun k hk => ite_eq_right (by have := mem_range.1 hk; omega)
  rw [← hasSum_nat_add_iff' i, h0, sub_zero]
  have hs : Summable (fun j => if m - i ≤ j then ν j else 0) :=
    hν.summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact hν.nonneg j; exact le_rfl])
      (fun j => by split_ifs <;> [exact le_rfl; exact hν.nonneg j])
  unfold tailProb
  convert hs.hasSum using 1
  funext j
  by_cases hmi : m - i ≤ j
  · rw [ite_eq_left hmi, ite_eq_left (by omega : m ≤ j + i ∧ i ≤ j + i), Nat.add_sub_cancel]
  · rw [ite_eq_right hmi, ite_eq_right (by omega : ¬ (m ≤ j + i ∧ i ≤ j + i))]

theorem natPMF_pmfConv {μ ν : ℕ → ℝ} (hμ : NatPMF μ) (hν : NatPMF ν) :
    NatPMF (pmfConv μ ν) where
  nonneg k := sum_nonneg fun i _ => mul_nonneg (hμ.nonneg i) (hν.nonneg _)
  hasSum := by
    let g : ℕ → ℕ → ℝ := fun i k => if i ≤ k then μ i * ν (k - i) else 0
    have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry g p := fun p => by
      dsimp [g, Function.uncurry]; split_ifs
      · exact mul_nonneg (hμ.nonneg p.1) (hν.nonneg _)
      · exact le_rfl
    have hrow : ∀ i, HasSum (fun k => g i k) (μ i) := fun i => by
      have h := (hasSum_shift_tail hν i 0).mul_left (μ i)
      rw [Nat.zero_sub, tailProb_zero hν, mul_one] at h
      convert h using 1
      funext k
      dsimp [g]
      by_cases hik : i ≤ k
      · rw [ite_eq_left hik, ite_eq_left ⟨Nat.zero_le k, hik⟩]
      · rw [ite_eq_right hik, ite_eq_right (fun h => hik h.2), mul_zero]
    have hg_sum : Summable (Function.uncurry g) :=
      (summable_prod_of_nonneg hg_nn).2 ⟨fun i => (hrow i).summable, by
        simpa only [Function.uncurry_apply_pair, fun i => (hrow i).tsum_eq] using hμ.summable⟩
    have hcol : ∀ k, HasSum (fun i => g i k) (pmfConv μ ν k) := fun k => by
      have hfin : ∑ i ∈ range (k + 1), g i k = pmfConv μ ν k := by
        unfold pmfConv
        refine sum_congr rfl fun i hi =>
          ite_eq_left (by have := mem_range.1 hi; omega)
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun i hi =>
        ite_eq_right (by rw [mem_range] at hi; omega)
    have hswap := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => Function.uncurry g p.swap)
      (fun p => hg_nn p.swap)).1 (hg_sum.comp_injective Prod.swap_injective)
    have hsum_conv : Summable (pmfConv μ ν) := by
      convert hswap.2 using 1
      funext k; exact (hcol k).tsum_eq.symm
    have hcomm := hg_sum.tsum_comm
    have hval : ∑' k, pmfConv μ ν k = 1 := by
      simp_rw [← (hcol _).tsum_eq, hcomm, (hrow _).tsum_eq]
      exact hμ.hasSum.tsum_eq
    rw [← hval]
    exact hsum_conv.hasSum

/-- Tail formula for discrete convolution: `Pr[X + Y ≥ m] = ∑_i Pr[X = i] Pr[Y ≥ m - i]`. -/
theorem tailProb_pmfConv {μ ν : ℕ → ℝ} (hμ : NatPMF μ) (hν : NatPMF ν) (m : ℕ) :
    tailProb (pmfConv μ ν) m = ∑' i, μ i * tailProb ν (m - i) := by
  let g : ℕ → ℕ → ℝ := fun i k => if m ≤ k ∧ i ≤ k then μ i * ν (k - i) else 0
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry g p := fun p => by
    dsimp [g, Function.uncurry]; split_ifs
    · exact mul_nonneg (hμ.nonneg p.1) (hν.nonneg _)
    · exact le_rfl
  have hrow : ∀ i, HasSum (fun k => g i k) (μ i * tailProb ν (m - i)) := fun i => by
    convert (hasSum_shift_tail hν i m).mul_left (μ i) using 1
    funext k; dsimp [g]; split_ifs <;> ring
  have hrow_sum : Summable fun i => μ i * tailProb ν (m - i) :=
    hμ.summable.of_nonneg_of_le
      (fun i => mul_nonneg (hμ.nonneg i) (tailProb_nonneg hν _))
      (fun i => mul_le_of_le_one_right (hμ.nonneg i) (tailProb_le_one hν _))
  have hg_sum : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg hg_nn).2 ⟨fun i => (hrow i).summable, by
      simpa only [Function.uncurry_apply_pair, fun i => (hrow i).tsum_eq] using hrow_sum⟩
  have hcol : ∀ k, HasSum (fun i => g i k) (if m ≤ k then pmfConv μ ν k else 0) := fun k => by
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk]
      have hfin : ∑ i ∈ range (k + 1), g i k = pmfConv μ ν k := by
        unfold pmfConv
        refine sum_congr rfl fun i hi =>
          ite_eq_left ⟨hmk, by have := mem_range.1 hi; omega⟩
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun i hi =>
        ite_eq_right (by rw [mem_range] at hi; omega)
    · rw [ite_eq_right hmk]
      have h0 : (fun i => g i k) = fun _ => 0 := funext fun i => by
        dsimp [g]; exact ite_eq_right (fun h => hmk h.1)
      rw [h0]; exact hasSum_zero
  have hcomm := hg_sum.tsum_comm
  change (∑' k, if m ≤ k then pmfConv μ ν k else 0) = _
  simp_rw [← (hcol _).tsum_eq, hcomm, (hrow _).tsum_eq]

/-- **Convolution closure of stochastic dominance** (App. A of arXiv:2408.15936): if `X₁ ⪯ Y₁`
and `X₂ ⪯ Y₂` (independent), then `X₁ + X₂ ⪯ Y₁ + Y₂`. -/
theorem StochDomNat.conv {μ₁ μ₂ ν₁ ν₂ : ℕ → ℝ} (hμ₁ : NatPMF μ₁) (hμ₂ : NatPMF μ₂)
    (hν₁ : NatPMF ν₁) (hν₂ : NatPMF ν₂)
    (h₁ : StochDomNat μ₁ ν₁) (h₂ : StochDomNat μ₂ ν₂) :
    StochDomNat (pmfConv μ₁ μ₂) (pmfConv ν₁ ν₂) := by
  intro m
  rw [tailProb_pmfConv hμ₁ hμ₂ m, tailProb_pmfConv hν₁ hν₂ m]
  have hs₁ : Summable fun i => μ₁ i * tailProb μ₂ (m - i) :=
    hμ₁.summable.of_nonneg_of_le (fun i => mul_nonneg (hμ₁.nonneg i) (tailProb_nonneg hμ₂ _))
      (fun i => mul_le_of_le_one_right (hμ₁.nonneg i) (tailProb_le_one hμ₂ _))
  have hs₂ : Summable fun i => μ₁ i * tailProb ν₂ (m - i) :=
    hμ₁.summable.of_nonneg_of_le (fun i => mul_nonneg (hμ₁.nonneg i) (tailProb_nonneg hν₂ _))
      (fun i => mul_le_of_le_one_right (hμ₁.nonneg i) (tailProb_le_one hν₂ _))
  have hs₃ : Summable fun i => tailProb ν₂ (m - i) * ν₁ i :=
    hν₁.summable.of_nonneg_of_le (fun i => mul_nonneg (tailProb_nonneg hν₂ _) (hν₁.nonneg i))
      (fun i => mul_le_of_le_one_left (hν₁.nonneg i) (tailProb_le_one hν₂ _))
  have hstep1 : ∑' i, μ₁ i * tailProb μ₂ (m - i) ≤ ∑' i, μ₁ i * tailProb ν₂ (m - i) :=
    hs₁.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (h₂ (m - i)) (hμ₁.nonneg i)) hs₂
  have hmono : Monotone fun i : ℕ => tailProb ν₂ (m - i) := fun a b hab =>
    tailProb_anti hν₂ (Nat.sub_le_sub_left hab m)
  have hstep2 := h₁.tsum_mul_le hμ₁ hν₁ hmono hs₃
  simp_rw [mul_comm (tailProb ν₂ _)] at hstep2
  exact hstep1.trans hstep2

/-- `n`-fold independent convolution of a `ℕ`-valued PMF `μ`. -/
def iterConv (μ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => diracZero
  | n + 1 => pmfConv (iterConv μ n) μ

theorem natPMF_iterConv {μ : ℕ → ℝ} (hμ : NatPMF μ) : ∀ n, NatPMF (iterConv μ n)
  | 0 => natPMF_diracZero
  | n + 1 => natPMF_pmfConv (natPMF_iterConv hμ n) hμ

theorem StochDomNat.iterConv_dom {μ ν : ℕ → ℝ} (hμ : NatPMF μ) (hν : NatPMF ν)
    (hdom : StochDomNat μ ν) : ∀ n, StochDomNat (iterConv μ n) (iterConv ν n)
  | 0 => StochDomNat.refl _
  | n + 1 =>
    (StochDomNat.iterConv_dom hμ hν hdom n).conv
      (natPMF_iterConv hμ n) hμ (natPMF_iterConv hν n) hν hdom

theorem stochDomNat_diracZero_le {μ : ℕ → ℝ} (hμ : NatPMF μ) : StochDomNat diracZero μ := by
  intro m
  rcases m with _ | m
  · rw [tailProb_zero natPMF_diracZero, tailProb_zero hμ]
  · have h0 : tailProb diracZero (m + 1) = 0 := by
      unfold tailProb diracZero
      have : (fun k : ℕ => if m + 1 ≤ k then if k = 0 then (1 : ℝ) else 0 else 0) = fun _ => 0 :=
        funext fun k => by
          by_cases h1 : m + 1 ≤ k
          · rw [ite_eq_left h1, ite_eq_right (by omega)]
          · rw [ite_eq_right h1]
      rw [this, tsum_zero]
    rw [h0]; exact tailProb_nonneg hμ _

theorem iterConv_stochDomNat_mono {μ : ℕ → ℝ} (hμ : NatPMF μ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    StochDomNat (iterConv μ n₁) (iterConv μ n₂) := by
  induction hn with
  | refl => exact StochDomNat.refl _
  | @step n _ ih =>
    refine ih.trans ?_
    intro m
    change tailProb (iterConv μ n) m ≤ tailProb (pmfConv (iterConv μ n) μ) m
    rw [tailProb_pmfConv (natPMF_iterConv hμ n) hμ m]
    have hstep : tailProb (iterConv μ n) m =
        ∑' i, iterConv μ n i * tailProb diracZero (m - i) := by
      have hconv : pmfConv (iterConv μ n) diracZero = iterConv μ n := by
        funext k
        unfold pmfConv diracZero
        rw [sum_eq_single k]
        · simp
        · intro i hi hik
          have : k - i ≠ 0 := by have := mem_range.1 hi; omega
          simp [this]
        · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self k)) h
      calc tailProb (iterConv μ n) m
          = tailProb (pmfConv (iterConv μ n) diracZero) m := by rw [hconv]
        _ = ∑' i, iterConv μ n i * tailProb diracZero (m - i) :=
            tailProb_pmfConv (natPMF_iterConv hμ n) natPMF_diracZero m
    rw [hstep]
    have hs1 : Summable fun i => iterConv μ n i * tailProb diracZero (m - i) :=
      (natPMF_iterConv hμ n).summable.of_nonneg_of_le
        (fun i => mul_nonneg ((natPMF_iterConv hμ n).nonneg i) (tailProb_nonneg natPMF_diracZero _))
        (fun i => mul_le_of_le_one_right ((natPMF_iterConv hμ n).nonneg i)
          (tailProb_le_one natPMF_diracZero _))
    have hs2 : Summable fun i => iterConv μ n i * tailProb μ (m - i) :=
      (natPMF_iterConv hμ n).summable.of_nonneg_of_le
        (fun i => mul_nonneg ((natPMF_iterConv hμ n).nonneg i) (tailProb_nonneg hμ _))
        (fun i => mul_le_of_le_one_right ((natPMF_iterConv hμ n).nonneg i) (tailProb_le_one hμ _))
    exact hs1.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (stochDomNat_diracZero_le hμ (m - i)) ((natPMF_iterConv hμ n).nonneg i)) hs2

/-- Compound random-sum PMF: distribution of `∑_{j=1}^N X_j` where `N ~ ρ` and `X_j ~ μ` i.i.d. -/
noncomputable def pmfCompound (ρ μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n, ρ n * iterConv μ n k

theorem natPMF_pmfCompound {ρ μ : ℕ → ℝ} (hρ : NatPMF ρ) (hμ : NatPMF μ) :
    NatPMF (pmfCompound ρ μ) where
  nonneg k := tsum_nonneg fun n => mul_nonneg (hρ.nonneg n) ((natPMF_iterConv hμ n).nonneg k)
  hasSum := by
    let g : ℕ → ℕ → ℝ := fun n k => ρ n * iterConv μ n k
    have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry g p := fun p =>
      mul_nonneg (hρ.nonneg p.1) ((natPMF_iterConv hμ p.1).nonneg p.2)
    have hrow : ∀ n, HasSum (fun k => g n k) (ρ n) := fun n => by
      simpa only [g, mul_one] using (natPMF_iterConv hμ n).hasSum.mul_left (ρ n)
    have hg_sum : Summable (Function.uncurry g) :=
      (summable_prod_of_nonneg hg_nn).2 ⟨fun n => (hrow n).summable, by
        simpa only [Function.uncurry_apply_pair, fun n => (hrow n).tsum_eq] using hρ.summable⟩
    have hswap := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => Function.uncurry g p.swap)
      (fun p => hg_nn p.swap)).1 (hg_sum.comp_injective Prod.swap_injective)
    have hcomm := hg_sum.tsum_comm
    have hsum_c : Summable (pmfCompound ρ μ) := hswap.2
    have hval : ∑' k, pmfCompound ρ μ k = 1 := by
      unfold pmfCompound
      rw [hcomm]
      simp_rw [(hrow _).tsum_eq]
      exact hρ.hasSum.tsum_eq
    rw [← hval]
    exact hsum_c.hasSum

theorem tailProb_pmfCompound {ρ μ : ℕ → ℝ} (hρ : NatPMF ρ) (hμ : NatPMF μ) (m : ℕ) :
    tailProb (pmfCompound ρ μ) m = ∑' n, ρ n * tailProb (iterConv μ n) m := by
  let g : ℕ → ℕ → ℝ := fun n k => if m ≤ k then ρ n * iterConv μ n k else 0
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry g p := fun p => by
    dsimp [g, Function.uncurry]; split_ifs
    · exact mul_nonneg (hρ.nonneg p.1) ((natPMF_iterConv hμ p.1).nonneg p.2)
    · exact le_rfl
  have hrow : ∀ n, HasSum (fun k => g n k) (ρ n * tailProb (iterConv μ n) m) := fun n => by
    have hs : Summable fun k => if m ≤ k then iterConv μ n k else 0 :=
      (natPMF_iterConv hμ n).summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact (natPMF_iterConv hμ n).nonneg k; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact (natPMF_iterConv hμ n).nonneg k])
    unfold tailProb
    convert hs.hasSum.mul_left (ρ n) using 1
    funext k; dsimp [g]; split_ifs <;> ring
  have hrow_sum : Summable fun n => ρ n * tailProb (iterConv μ n) m :=
    hρ.summable.of_nonneg_of_le
      (fun n => mul_nonneg (hρ.nonneg n) (tailProb_nonneg (natPMF_iterConv hμ n) m))
      (fun n => mul_le_of_le_one_right (hρ.nonneg n) (tailProb_le_one (natPMF_iterConv hμ n) m))
  have hg_sum : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg hg_nn).2 ⟨fun n => (hrow n).summable, by
      simpa only [Function.uncurry_apply_pair, fun n => (hrow n).tsum_eq] using hrow_sum⟩
  have hcol : ∀ k, HasSum (fun n => g n k) (if m ≤ k then pmfCompound ρ μ k else 0) := fun k => by
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk]
      have hs : Summable fun n => ρ n * iterConv μ n k := by
        refine (hg_sum.comp_injective (Prod.mk_left_injective k)).congr fun n => ?_
        dsimp [g, Function.uncurry]; exact ite_eq_left hmk
      unfold pmfCompound
      convert hs.hasSum using 1
      funext n; dsimp [g]; exact ite_eq_left hmk
    · rw [ite_eq_right hmk]
      have h0 : (fun n => g n k) = fun _ => 0 := funext fun n => by
        dsimp [g]; exact ite_eq_right hmk
      rw [h0]; exact hasSum_zero
  have hcomm := hg_sum.tsum_comm
  change (∑' k, if m ≤ k then pmfCompound ρ μ k else 0) = _
  simp_rw [← (hcol _).tsum_eq, hcomm, (hrow _).tsum_eq]

/-- **Compound random-sum stochastic dominance** (App. A of arXiv:2408.15936): if `N₁ ⪯ N₂`
and `X ⪯ Y`, then the compound sum `∑_{j=1}^{N₁} X_j` is stochastically dominated by
`∑_{j=1}^{N₂} Y_j`. -/
theorem StochDomNat.compound {ρ₁ ρ₂ μ ν : ℕ → ℝ} (hρ₁ : NatPMF ρ₁) (hρ₂ : NatPMF ρ₂)
    (hμ : NatPMF μ) (hν : NatPMF ν) (hρ : StochDomNat ρ₁ ρ₂) (hμν : StochDomNat μ ν) :
    StochDomNat (pmfCompound ρ₁ μ) (pmfCompound ρ₂ ν) := by
  intro m
  rw [tailProb_pmfCompound hρ₁ hμ m, tailProb_pmfCompound hρ₂ hν m]
  have hs1 : Summable fun n => ρ₁ n * tailProb (iterConv μ n) m :=
    hρ₁.summable.of_nonneg_of_le
      (fun n => mul_nonneg (hρ₁.nonneg n) (tailProb_nonneg (natPMF_iterConv hμ n) m))
      (fun n => mul_le_of_le_one_right (hρ₁.nonneg n) (tailProb_le_one (natPMF_iterConv hμ n) m))
  have hs2 : Summable fun n => ρ₁ n * tailProb (iterConv ν n) m :=
    hρ₁.summable.of_nonneg_of_le
      (fun n => mul_nonneg (hρ₁.nonneg n) (tailProb_nonneg (natPMF_iterConv hν n) m))
      (fun n => mul_le_of_le_one_right (hρ₁.nonneg n) (tailProb_le_one (natPMF_iterConv hν n) m))
  have hs3 : Summable fun n => tailProb (iterConv ν n) m * ρ₂ n :=
    hρ₂.summable.of_nonneg_of_le
      (fun n => mul_nonneg (tailProb_nonneg (natPMF_iterConv hν n) m) (hρ₂.nonneg n))
      (fun n => mul_le_of_le_one_left (hρ₂.nonneg n) (tailProb_le_one (natPMF_iterConv hν n) m))
  have hstep1 : ∑' n, ρ₁ n * tailProb (iterConv μ n) m ≤ ∑' n, ρ₁ n * tailProb (iterConv ν n) m :=
    hs1.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
      (hμν.iterConv_dom hμ hν n m) (hρ₁.nonneg n)) hs2
  have hmono : Monotone fun n => tailProb (iterConv ν n) m := fun a b hab =>
    iterConv_stochDomNat_mono hν hab m
  have hstep2 := hρ.tsum_mul_le hρ₁ hρ₂ hmono hs3
  simp_rw [mul_comm (tailProb (iterConv ν _) m)] at hstep2
  exact hstep1.trans hstep2

end StochDomNat

/-! ## Part 3: Quantum `[[2m, 2m - 2, 2]]` iceberg Bell-pair distillation protocol -/

section QuantumProtocol

/-- The two stabilizer generators `X^{⊗ 2m}` and `Z^{⊗ 2m}` of the `[[2m, 2m - 2, 2]]` iceberg
code (`Zoo.Iceberg.code m`). -/
def edGenerators (m : ℕ) : Fin 2 → Pauli (Fin (2 * m)) :=
  ![Pauli.ofX 1, Pauli.ofZ 1]

theorem edGenerators_zero (m : ℕ) : edGenerators m 0 = Pauli.ofX 1 := rfl
theorem edGenerators_one (m : ℕ) : edGenerators m 1 = Pauli.ofZ 1 := rfl

theorem edGenerators_isGeneratedBy (m : ℕ) :
    (Zoo.Iceberg.code m).IsGeneratedBy (edGenerators m) := by
  rw [StabCode.IsGeneratedBy]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro P ⟨j, rfl⟩
    fin_cases j
    · exact CSSCode.ofX_mem_toStabCode (Submodule.subset_span rfl)
    · exact CSSCode.ofZ_mem_toStabCode (Submodule.subset_span rfl)
  · intro P hP
    rw [Zoo.Iceberg.code] at hP
    change P ∈ (Zoo.Iceberg.css m).toStabCode at hP
    rw [CSSCode.mem_toStabCode] at hP
    rcases hP with ⟨hx, hz, hph⟩
    have hx' := Zoo.Iceberg.eq_zero_or_eq_one_of_mem hx
    have hz' := Zoo.Iceberg.eq_zero_or_eq_one_of_mem hz
    have hP_eq : P = Pauli.ofX P.x * Pauli.ofZ P.z := by
      ext
      · simp
      · simp
      · simp [hph]
    rw [hP_eq]
    have hmem0 : Pauli.ofX (1 : Fin (2 * m) → F2) ∈ Subgroup.closure (Set.range (edGenerators m)) :=
      Subgroup.subset_closure ⟨0, rfl⟩
    have hmem1 : Pauli.ofZ (1 : Fin (2 * m) → F2) ∈ Subgroup.closure (Set.range (edGenerators m)) :=
      Subgroup.subset_closure ⟨1, rfl⟩
    rcases hx' with hx0 | hx1 <;> rcases hz' with hz0 | hz1
    · rw [hx0, hz0]; simp
    · rw [hx0, hz1]; simpa using hmem1
    · rw [hx1, hz0]; simpa using hmem0
    · rw [hx1, hz1]; exact Subgroup.mul_mem _ hmem0 hmem1

theorem sympSyndrome_edGenerators_apply (m : ℕ) (v : Symp (Fin (2 * m)) F2) :
    StabCode.sympSyndrome (edGenerators m) v 0 = ∑ i, Symp.z v i ∧
      StabCode.sympSyndrome (edGenerators m) v 1 = ∑ i, Symp.x v i := by
  constructor
  · rw [BellPair.sympSyndrome_apply, edGenerators_zero, Symp.form_eq_add]
    have hto : (Pauli.ofX (1 : Fin (2 * m) → F2) : Pauli (Fin (2 * m))).toSymp =
        Symp.mk (1 : Fin (2 * m) → F2) (0 : Fin (2 * m) → F2) := Symp.ext_xz rfl rfl
    rw [hto]
    simp [dotProduct]
  · rw [BellPair.sympSyndrome_apply, edGenerators_one, Symp.form_eq_add]
    have hto : (Pauli.ofZ (1 : Fin (2 * m) → F2) : Pauli (Fin (2 * m))).toSymp =
        Symp.mk (0 : Fin (2 * m) → F2) (1 : Fin (2 * m) → F2) := Symp.ext_xz rfl rfl
    rw [hto]
    simp [dotProduct]

theorem sympSyndrome_edGenerators_eq_zero_iff (m : ℕ) (v : Symp (Fin (2 * m)) F2) :
    StabCode.sympSyndrome (edGenerators m) v = 0 ↔
      (∑ i, Symp.z v i = 0) ∧ (∑ i, Symp.x v i = 0) := by
  have ⟨h0, h1⟩ := sympSyndrome_edGenerators_apply m v
  constructor
  · intro h
    exact ⟨by rw [← h0, h]; rfl, by rw [← h1, h]; rfl⟩
  · rintro ⟨hz, hx⟩
    ext j
    fin_cases j
    · simpa [h0] using hz
    · simpa [h1] using hx

/-- Every weight-1 Bell-pair Pauli error is detected by the `[[2m, 2m - 2, 2]]` iceberg checks. -/
theorem sympSyndrome_edGenerators_ne_zero_of_card_eq_one {m : ℕ} {v : Symp (Fin (2 * m)) F2}
    (hcard : (errorSupp v).card = 1) : StabCode.sympSyndrome (edGenerators m) v ≠ 0 := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hcard
  have hjmem : j ∈ errorSupp v := by rw [hj]; exact mem_singleton_self j
  have hvj : Symp.x v j ≠ 0 ∨ Symp.z v j ≠ 0 := (mem_filter.1 hjmem).2
  have hzero : ∀ i, i ≠ j → Symp.x v i = 0 ∧ Symp.z v i = 0 := by
    intro i hij
    have hi : i ∉ errorSupp v := by rw [hj]; exact notMem_singleton.2 hij
    simp only [errorSupp, mem_filter, mem_univ, true_and, not_or, not_ne_iff] at hi
    exact hi
  intro hsym
  obtain ⟨hz, hx⟩ := (sympSyndrome_edGenerators_eq_zero_iff m v).1 hsym
  rw [sum_eq_single j (fun i _ hij => (hzero i hij).2) (fun h => absurd (mem_univ j) h)] at hz
  rw [sum_eq_single j (fun i _ hij => (hzero i hij).1) (fun h => absurd (mem_univ j) h)] at hx
  rcases hvj with h | h
  · exact h hx
  · exact h hz

private theorem sum_fin_two_mul {m : ℕ} (hm : 1 ≤ m) (f : Fin (2 * m) → F2) :
    ∑ i : Fin (2 * m), f i =
      (∑ j : Fin (2 * m - 2), f ⟨j.val, by omega⟩) +
        f ⟨2 * m - 2, by omega⟩ + f ⟨2 * m - 1, by omega⟩ := by
  have h1 : 2 * m = (2 * m - 2) + 1 + 1 := by omega
  have hsplit : ∀ (n : ℕ) (g : Fin (n + 1) → F2),
      ∑ i : Fin (n + 1), g i = (∑ j : Fin n, g ⟨j.val, by omega⟩) + g ⟨n, by omega⟩ := by
    intro n g
    rw [Fin.sum_univ_castSucc]
    rfl
  let g₁ : Fin ((2 * m - 2) + 1 + 1) → F2 := fun i => f ⟨i.val, by omega⟩
  have heq : ∑ i : Fin (2 * m), f i = ∑ i : Fin ((2 * m - 2) + 1 + 1), g₁ i :=
    Fintype.sum_equiv (finCongr h1) _ _ fun i => rfl
  rw [heq, hsplit ((2 * m - 2) + 1) g₁, hsplit (2 * m - 2) (fun j => g₁ ⟨j.val, by omega⟩)]
  have hidx2 : (⟨(2 * m - 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
    Fin.ext (show (2 * m - 2) + 1 = 2 * m - 1 by omega)
  simp only [g₁, hidx2]

private theorem sum_const_even_f2 {m : ℕ} (c : F2) :
    ∑ _j : Fin (2 * m - 2), c = 0 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have heven : 2 * m - 2 = (m - 1) + (m - 1) := by omega
  rw [heven, Nat.cast_add, show ((m - 1 : ℕ) : F2) + ((m - 1 : ℕ) : F2) = 0 from F2.add_self _,
    zero_mul]

/-- Explicit `F2`-linear CNOT unencoding map for the `[[2m, 2m - 2, 2]]` iceberg code:
puts logical `X`-bits on `0..2m-3`, `Z`-check parity `∑ a_j` on `2m-2`, and gauge bit on `2m-1`. -/
def unencodeMap (m : ℕ) (hm : 1 ≤ m) (a : Fin (2 * m) → F2) (i : Fin (2 * m)) : F2 :=
  if i.val < 2 * m - 2 then a i + a ⟨2 * m - 1, by omega⟩
  else if i.val = 2 * m - 2 then ∑ j, a j
  else a ⟨2 * m - 1, by omega⟩

/-- Explicit inverse of `unencodeMap`. -/
def unencodeInv (m : ℕ) (hm : 1 ≤ m) (b : Fin (2 * m) → F2) (i : Fin (2 * m)) : F2 :=
  if i.val < 2 * m - 2 then b i + b ⟨2 * m - 1, by omega⟩
  else if i.val = 2 * m - 2 then
    b ⟨2 * m - 2, by omega⟩ + (∑ j : Fin (2 * m - 2), b ⟨j.val, by omega⟩) +
      b ⟨2 * m - 1, by omega⟩
  else b ⟨2 * m - 1, by omega⟩

/-- Dual map `(L⁻¹)ᵀ` on `Z`-vectors for the CNOT unencoding unitary: puts logical `Z`-bits on
`0..2m-3`, gauge bit on `2m-2`, and `X`-check parity `∑ z_j` on `2m-1`. -/
def unencodeDual (m : ℕ) (hm : 1 ≤ m) (z : Fin (2 * m) → F2) (i : Fin (2 * m)) : F2 :=
  if i.val < 2 * m - 2 then z i + z ⟨2 * m - 2, by omega⟩
  else if i.val = 2 * m - 2 then z ⟨2 * m - 2, by omega⟩
  else ∑ j, z j

theorem unencodeMap_add (m : ℕ) (hm : 1 ≤ m) (a₁ a₂ : Fin (2 * m) → F2) :
    unencodeMap m hm (a₁ + a₂) = unencodeMap m hm a₁ + unencodeMap m hm a₂ := by
  funext i
  simp only [Pi.add_apply, unencodeMap]
  split_ifs
  · ring
  · exact Finset.sum_add_distrib
  · rfl

theorem unencodeInv_add (m : ℕ) (hm : 1 ≤ m) (b₁ b₂ : Fin (2 * m) → F2) :
    unencodeInv m hm (b₁ + b₂) = unencodeInv m hm b₁ + unencodeInv m hm b₂ := by
  funext i
  simp only [Pi.add_apply, unencodeInv]
  split_ifs
  · ring
  · rw [Finset.sum_add_distrib]; ring
  · rfl

theorem unencodeInv_unencodeMap (m : ℕ) (hm : 1 ≤ m) (a : Fin (2 * m) → F2) :
    unencodeInv m hm (unencodeMap m hm a) = a := by
  funext i
  have hiLt := i.isLt
  unfold unencodeInv unencodeMap
  by_cases h1 : i.val < 2 * m - 2
  · rw [ite_eq_left h1, ite_eq_left h1,
      ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
      ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega),
      add_assoc, F2.add_self, add_zero]
  · by_cases h2 : i.val = 2 * m - 2
    · have hi : i = ⟨2 * m - 2, by omega⟩ := Fin.ext h2
      rw [ite_eq_right h1, ite_eq_left h2,
        ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl,
        ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
        ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega)]
      have hsumj : ∑ j : Fin (2 * m - 2),
          (if j.val < 2 * m - 2 then a ⟨j.val, by omega⟩ + a ⟨2 * m - 1, by omega⟩
           else if j.val = 2 * m - 2 then ∑ k, a k else a ⟨2 * m - 1, by omega⟩) =
          ∑ j : Fin (2 * m - 2), a ⟨j.val, by omega⟩ := by
        have : ∀ j : Fin (2 * m - 2),
            (if j.val < 2 * m - 2 then a ⟨j.val, by omega⟩ + a ⟨2 * m - 1, by omega⟩
             else if j.val = 2 * m - 2 then ∑ k, a k else a ⟨2 * m - 1, by omega⟩) =
            a ⟨j.val, by omega⟩ + a ⟨2 * m - 1, by omega⟩ := fun j => ite_eq_left j.isLt
        simp_rw [this, sum_add_distrib, sum_const_even_f2, add_zero]
      rw [hsumj, sum_fin_two_mul hm a]
      conv_rhs => rw [hi]
      calc (∑ j : Fin (2 * m - 2), a ⟨j.val, by omega⟩) + a ⟨2 * m - 2, by omega⟩ +
            a ⟨2 * m - 1, by omega⟩ + (∑ j : Fin (2 * m - 2), a ⟨j.val, by omega⟩) +
            a ⟨2 * m - 1, by omega⟩
          = ((∑ j : Fin (2 * m - 2), a ⟨j.val, by omega⟩) +
              (∑ j : Fin (2 * m - 2), a ⟨j.val, by omega⟩)) +
            (a ⟨2 * m - 1, by omega⟩ + a ⟨2 * m - 1, by omega⟩) + a ⟨2 * m - 2, by omega⟩ := by
            ring
        _ = a ⟨2 * m - 2, by omega⟩ := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
    · have hi : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (show i.val = 2 * m - 1 by omega)
      rw [ite_eq_right h1, ite_eq_right h2,
        ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
        ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega)]
      conv_rhs => rw [hi]

theorem unencodeMap_unencodeInv (m : ℕ) (hm : 1 ≤ m) (b : Fin (2 * m) → F2) :
    unencodeMap m hm (unencodeInv m hm b) = b := by
  funext i
  have hiLt := i.isLt
  unfold unencodeMap unencodeInv
  by_cases h1 : i.val < 2 * m - 2
  · rw [ite_eq_left h1, ite_eq_left h1,
      ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
      ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega),
      add_assoc, F2.add_self, add_zero]
  · by_cases h2 : i.val = 2 * m - 2
    · have hi : i = ⟨2 * m - 2, by omega⟩ := Fin.ext h2
      rw [ite_eq_right h1, ite_eq_left h2, sum_fin_two_mul hm]
      have hsumj : ∑ j : Fin (2 * m - 2),
          (if j.val < 2 * m - 2 then b ⟨j.val, by omega⟩ + b ⟨2 * m - 1, by omega⟩
           else if j.val = 2 * m - 2 then
             b ⟨2 * m - 2, by omega⟩ + (∑ k : Fin (2 * m - 2), b ⟨k.val, by omega⟩) +
               b ⟨2 * m - 1, by omega⟩
           else b ⟨2 * m - 1, by omega⟩) =
          ∑ j : Fin (2 * m - 2), b ⟨j.val, by omega⟩ := by
        have : ∀ j : Fin (2 * m - 2),
            (if j.val < 2 * m - 2 then b ⟨j.val, by omega⟩ + b ⟨2 * m - 1, by omega⟩
             else if j.val = 2 * m - 2 then
               b ⟨2 * m - 2, by omega⟩ + (∑ k : Fin (2 * m - 2), b ⟨k.val, by omega⟩) +
                 b ⟨2 * m - 1, by omega⟩
             else b ⟨2 * m - 1, by omega⟩) =
            b ⟨j.val, by omega⟩ + b ⟨2 * m - 1, by omega⟩ := fun j => ite_eq_left j.isLt
        simp_rw [this, sum_add_distrib, sum_const_even_f2, add_zero]
      rw [hsumj,
        ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl,
        ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
        ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega)]
      conv_rhs => rw [hi]
      calc (∑ j : Fin (2 * m - 2), b ⟨j.val, by omega⟩) +
            (b ⟨2 * m - 2, by omega⟩ + (∑ j : Fin (2 * m - 2), b ⟨j.val, by omega⟩) +
              b ⟨2 * m - 1, by omega⟩) + b ⟨2 * m - 1, by omega⟩
          = ((∑ j : Fin (2 * m - 2), b ⟨j.val, by omega⟩) +
              (∑ j : Fin (2 * m - 2), b ⟨j.val, by omega⟩)) +
            (b ⟨2 * m - 1, by omega⟩ + b ⟨2 * m - 1, by omega⟩) + b ⟨2 * m - 2, by omega⟩ := by
            ring
        _ = b ⟨2 * m - 2, by omega⟩ := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
    · have hi : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (show i.val = 2 * m - 1 by omega)
      rw [ite_eq_right h1, ite_eq_right h2,
        ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
        ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega)]
      conv_rhs => rw [hi]

theorem unencodeDual_dotProduct (m : ℕ) (hm : 1 ≤ m) (z b : Fin (2 * m) → F2) :
    unencodeDual m hm z ⬝ᵥ b = z ⬝ᵥ unencodeInv m hm b := by
  simp only [dotProduct]
  rw [sum_fin_two_mul hm, sum_fin_two_mul hm]
  have hL : ∑ j : Fin (2 * m - 2), unencodeDual m hm z ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩ =
      (∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩) +
        z ⟨2 * m - 2, by omega⟩ * (∑ j : Fin (2 * m - 2), b ⟨j.val, by omega⟩) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [unencodeDual, j.isLt, ↓reduceIte]; ring
  have hR : ∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩ * unencodeInv m hm b ⟨j.val, by omega⟩ =
      (∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩ * b ⟨j.val, by omega⟩) +
        (∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩) * b ⟨2 * m - 1, by omega⟩ := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [unencodeInv, j.isLt, ↓reduceIte]; ring
  rw [hL, hR]
  simp only [unencodeDual, unencodeInv, show ¬ (2 * m - 2 < 2 * m - 2) by omega, ↓reduceIte,
    show ¬ (2 * m - 1 < 2 * m - 2) by omega, show ¬ (2 * m - 1 = 2 * m - 2) by omega]
  rw [sum_fin_two_mul hm z]
  ring

/-- The symplectic action of the CNOT unencoding unitary `unencodeMat m hm` on Pauli labels. -/
def unencodeSymp (m : ℕ) (hm : 1 ≤ m) (v : Symp (Fin (2 * m)) F2) : Symp (Fin (2 * m)) F2 :=
  Symp.mk (unencodeMap m hm (Symp.x v)) (unencodeDual m hm (Symp.z v))

/-- Inverse of `unencodeDual` on `Z`-vectors. -/
def unencodeDualInv (m : ℕ) (hm : 1 ≤ m) (z' : Fin (2 * m) → F2) (i : Fin (2 * m)) : F2 :=
  if i.val < 2 * m - 2 then z' i + z' ⟨2 * m - 2, by omega⟩
  else if i.val = 2 * m - 2 then z' ⟨2 * m - 2, by omega⟩
  else z' ⟨2 * m - 1, by omega⟩ + (∑ j : Fin (2 * m - 2), z' ⟨j.val, by omega⟩) +
    z' ⟨2 * m - 2, by omega⟩

theorem unencodeDualInv_unencodeDual (m : ℕ) (hm : 1 ≤ m) (z : Fin (2 * m) → F2) :
    unencodeDualInv m hm (unencodeDual m hm z) = z := by
  funext i
  have hiLt := i.isLt
  unfold unencodeDualInv unencodeDual
  by_cases h1 : i.val < 2 * m - 2
  · rw [ite_eq_left h1, ite_eq_left h1,
      ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl,
      add_assoc, F2.add_self, add_zero]
  · by_cases h2 : i.val = 2 * m - 2
    · have hi : i = ⟨2 * m - 2, by omega⟩ := Fin.ext h2
      rw [ite_eq_right h1, ite_eq_left h2,
        ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl, hi]
    · have hi : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (show i.val = 2 * m - 1 by omega)
      rw [ite_eq_right h1, ite_eq_right h2,
        ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
        ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega),
        ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl]
      conv_rhs => rw [hi]
      have hsumj : ∑ j : Fin (2 * m - 2),
          (if j.val < 2 * m - 2 then z ⟨j.val, by omega⟩ + z ⟨2 * m - 2, by omega⟩
           else if j.val = 2 * m - 2 then z ⟨2 * m - 2, by omega⟩ else ∑ k, z k) =
          ∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩ := by
        have : ∀ j : Fin (2 * m - 2),
            (if j.val < 2 * m - 2 then z ⟨j.val, by omega⟩ + z ⟨2 * m - 2, by omega⟩
             else if j.val = 2 * m - 2 then z ⟨2 * m - 2, by omega⟩ else ∑ k, z k) =
            z ⟨j.val, by omega⟩ + z ⟨2 * m - 2, by omega⟩ := fun j => ite_eq_left j.isLt
        simp_rw [this, sum_add_distrib, sum_const_even_f2, add_zero]
      rw [hsumj, sum_fin_two_mul hm z]
      calc (∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩) + z ⟨2 * m - 2, by omega⟩ +
            z ⟨2 * m - 1, by omega⟩ + (∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩) +
            z ⟨2 * m - 2, by omega⟩
          = ((∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩) +
              (∑ j : Fin (2 * m - 2), z ⟨j.val, by omega⟩)) +
            (z ⟨2 * m - 2, by omega⟩ + z ⟨2 * m - 2, by omega⟩) + z ⟨2 * m - 1, by omega⟩ := by
            ring
        _ = z ⟨2 * m - 1, by omega⟩ := by rw [F2.add_self, F2.add_self, zero_add, zero_add]

theorem unencodeDual_unencodeDualInv (m : ℕ) (hm : 1 ≤ m) (z' : Fin (2 * m) → F2) :
    unencodeDual m hm (unencodeDualInv m hm z') = z' := by
  funext i
  have hiLt := i.isLt
  unfold unencodeDual unencodeDualInv
  by_cases h1 : i.val < 2 * m - 2
  · rw [ite_eq_left h1, ite_eq_left h1,
      ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl,
      add_assoc, F2.add_self, add_zero]
  · by_cases h2 : i.val = 2 * m - 2
    · have hi : i = ⟨2 * m - 2, by omega⟩ := Fin.ext h2
      rw [ite_eq_right h1, ite_eq_left h2,
        ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl]
      conv_rhs => rw [hi]
    · have hi : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (show i.val = 2 * m - 1 by omega)
      rw [ite_eq_right h1, ite_eq_right h2, sum_fin_two_mul hm]
      conv_rhs => rw [hi]
      have hsumj : ∑ j : Fin (2 * m - 2),
          (if j.val < 2 * m - 2 then z' ⟨j.val, by omega⟩ + z' ⟨2 * m - 2, by omega⟩
           else if j.val = 2 * m - 2 then z' ⟨2 * m - 2, by omega⟩
           else z' ⟨2 * m - 1, by omega⟩ + (∑ k : Fin (2 * m - 2), z' ⟨k.val, by omega⟩) +
             z' ⟨2 * m - 2, by omega⟩) =
          ∑ j : Fin (2 * m - 2), z' ⟨j.val, by omega⟩ := by
        have : ∀ j : Fin (2 * m - 2),
            (if j.val < 2 * m - 2 then z' ⟨j.val, by omega⟩ + z' ⟨2 * m - 2, by omega⟩
             else if j.val = 2 * m - 2 then z' ⟨2 * m - 2, by omega⟩
             else z' ⟨2 * m - 1, by omega⟩ + (∑ k : Fin (2 * m - 2), z' ⟨k.val, by omega⟩) +
               z' ⟨2 * m - 2, by omega⟩) =
            z' ⟨j.val, by omega⟩ + z' ⟨2 * m - 2, by omega⟩ := fun j => ite_eq_left j.isLt
        simp_rw [this, sum_add_distrib, sum_const_even_f2, add_zero]
      rw [hsumj,
        ite_eq_right (show ¬ (2 * m - 2 < 2 * m - 2) by omega), ite_eq_left rfl,
        ite_eq_right (show ¬ (2 * m - 1 < 2 * m - 2) by omega),
        ite_eq_right (show ¬ (2 * m - 1 = 2 * m - 2) by omega)]
      calc (∑ j : Fin (2 * m - 2), z' ⟨j.val, by omega⟩) + z' ⟨2 * m - 2, by omega⟩ +
            (z' ⟨2 * m - 1, by omega⟩ + (∑ j : Fin (2 * m - 2), z' ⟨j.val, by omega⟩) +
              z' ⟨2 * m - 2, by omega⟩)
          = ((∑ j : Fin (2 * m - 2), z' ⟨j.val, by omega⟩) +
              (∑ j : Fin (2 * m - 2), z' ⟨j.val, by omega⟩)) +
            (z' ⟨2 * m - 2, by omega⟩ + z' ⟨2 * m - 2, by omega⟩) + z' ⟨2 * m - 1, by omega⟩ := by
            ring
        _ = z' ⟨2 * m - 1, by omega⟩ := by rw [F2.add_self, F2.add_self, zero_add, zero_add]

/-- The symplectic bijection `unencodeSymp` as an equivalence. -/
def unencodeSympEquiv (m : ℕ) (hm : 1 ≤ m) :
    Symp (Fin (2 * m)) F2 ≃ Symp (Fin (2 * m)) F2 where
  toFun := unencodeSymp m hm
  invFun w := Symp.mk (unencodeInv m hm (Symp.x w)) (unencodeDualInv m hm (Symp.z w))
  left_inv v := Symp.ext_xz
    (by simp only [unencodeSymp, Symp.x_mk, unencodeInv_unencodeMap])
    (by simp only [unencodeSymp, Symp.z_mk, unencodeDualInv_unencodeDual])
  right_inv w := Symp.ext_xz
    (by simp only [unencodeSymp, Symp.x_mk, unencodeMap_unencodeInv])
    (by simp only [unencodeSymp, Symp.z_mk, unencodeDual_unencodeDualInv])

/-- The explicit bilateral CNOT unencoding unitary matrix `U` on `2m` qubits (`U |a⟩ = |L a⟩`). -/
def unencodeMat (m : ℕ) (hm : 1 ≤ m) :
    Matrix (Fin (2 * m) → F2) (Fin (2 * m) → F2) ℂ :=
  fun b a => if b = unencodeMap m hm a then 1 else 0

theorem unencodeMat_conjTranspose_eq_transpose (m : ℕ) (hm : 1 ≤ m) :
    (unencodeMat m hm)ᴴ = (unencodeMat m hm)ᵀ := by
  ext a b
  simp only [conjTranspose_apply, transpose_apply, unencodeMat]
  split_ifs <;> simp

theorem unencodeMat_mem_unitaryGroup (m : ℕ) (hm : 1 ≤ m) :
    unencodeMat m hm ∈ Matrix.unitaryGroup (Fin (2 * m) → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (unencodeMat m hm)ᴴ * unencodeMat m hm = 1
  ext a₁ a₂
  rw [unencodeMat_conjTranspose_eq_transpose, Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, unencodeMat, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (unencodeMap m hm a₁)]
  · rw [ite_eq_left rfl]
    have hiff : unencodeMap m hm a₁ = unencodeMap m hm a₂ ↔ a₁ = a₂ :=
      ⟨fun h => by simpa [unencodeInv_unencodeMap] using congrArg (unencodeInv m hm) h,
        congrArg _⟩
    simp [hiff]
  · intro b _ hb
    rw [ite_eq_right hb, ite_self]
  · intro h; exact absurd (mem_univ _) h

/-- Bilateral conjugation of a Hermitian Pauli operator by `unencodeMat` yields `unencodeSymp`
up to a fourth root of unity. -/
theorem exists_unencodeMat_conj_herm (m : ℕ) (hm : 1 ≤ m) (v : Symp (Fin (2 * m)) F2) :
    ∃ k : ℕ, unencodeMat m hm * Pauli.toMatrix (Pauli.herm v) * (unencodeMat m hm)ᵀ =
      Complex.I ^ k • Pauli.toMatrix (Pauli.herm (unencodeSymp m hm v)) := by
  let P := Pauli.herm v
  let Q := Pauli.herm (unencodeSymp m hm v)
  refine ⟨(P.phase - Q.phase).val, ?_⟩
  ext b b'
  have hlhs : (unencodeMat m hm * Pauli.toMatrix P * (unencodeMat m hm)ᵀ) b b' =
      Pauli.toMatrix P (unencodeInv m hm b) (unencodeInv m hm b') := by
    simp only [Matrix.mul_apply, transpose_apply, unencodeMat]
    rw [Finset.sum_eq_single (unencodeInv m hm b')]
    · rw [unencodeMap_unencodeInv, ite_eq_left rfl, mul_one]
      rw [Finset.sum_eq_single (unencodeInv m hm b)]
      · rw [unencodeMap_unencodeInv, ite_eq_left rfl, one_mul]
      · intro a _ ha
        have hne : b ≠ unencodeMap m hm a := fun h =>
          ha (by rw [h, unencodeInv_unencodeMap])
        rw [ite_eq_right hne, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    · intro a' _ ha'
      have hne : b' ≠ unencodeMap m hm a' := fun h =>
        ha' (by rw [h, unencodeInv_unencodeMap])
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [hlhs, Matrix.smul_apply, smul_eq_mul, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
  have hPx : P.x = Symp.x v := rfl
  have hPz : P.z = Symp.z v := rfl
  have hQx : Q.x = unencodeMap m hm (Symp.x v) := rfl
  have hQz : Q.z = unencodeDual m hm (Symp.z v) := rfl
  have hiff : unencodeInv m hm b = unencodeInv m hm b' + Symp.x v ↔
      b = b' + unencodeMap m hm (Symp.x v) := by
    constructor
    · intro h
      have := congrArg (unencodeMap m hm) h
      rwa [unencodeMap_add, unencodeMap_unencodeInv, unencodeMap_unencodeInv] at this
    · intro h
      have := congrArg (unencodeInv m hm) h
      rwa [unencodeInv_add, unencodeInv_unencodeMap] at this
  have hdot : Symp.z v ⬝ᵥ unencodeInv m hm b' = unencodeDual m hm (Symp.z v) ⬝ᵥ b' :=
    (unencodeDual_dotProduct m hm (Symp.z v) b').symm
  rw [hPx, hPz, hQx, hQz, hdot]
  by_cases hc : b = b' + unencodeMap m hm (Symp.x v)
  · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
    have hphase : Complex.I ^ (P.phase - Q.phase).val * Complex.I ^ Q.phase.val =
        Complex.I ^ P.phase.val := by
      have hI4 : ∀ a b : ZMod 4,
          Complex.I ^ a.val * Complex.I ^ b.val = Complex.I ^ (a + b).val := by
        intro a b
        have hIpow4 : Complex.I ^ 4 = 1 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num
        have hmod : ∀ n : ℕ, Complex.I ^ (n % 4) = Complex.I ^ n := fun n => by
          conv_rhs => rw [← Nat.div_add_mod n 4]
          rw [pow_add, pow_mul, hIpow4, one_pow, one_mul]
        rw [← pow_add, ZMod.val_add, hmod]
      rw [hI4, sub_add_cancel]
    change Complex.I ^ P.phase.val * (-1 : ℂ) ^ (unencodeDual m hm (Symp.z v) ⬝ᵥ b').val =
      Complex.I ^ (P.phase - Q.phase).val *
        (Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (unencodeDual m hm (Symp.z v) ⬝ᵥ b').val)
    rw [← mul_assoc, hphase]
  · rw [ite_eq_right hc, ite_eq_right (mt hiff.1 hc), mul_zero]

/-- **Bilateral CNOT unencoding on Bell-diagonal states:** `(U ⊗ U) ρ (U ⊗ U)ᴴ` permutes the
Bell-diagonal weights by `unencodeSympEquiv m hm`. -/
theorem unencodeMat_kronecker_bellDiag (m : ℕ) (hm : 1 ≤ m) (c : Symp (Fin (2 * m)) F2 → ℂ) :
    (unencodeMat m hm ⊗ₖ unencodeMat m hm) * (Pauli.hermBasis (Fin (2 * m))).bellDiag c *
      (unencodeMat m hm ⊗ₖ unencodeMat m hm)ᴴ =
      (Pauli.hermBasis (Fin (2 * m))).bellDiag fun w => c ((unencodeSympEquiv m hm).symm w) := by
  simp only [HermitianErrorBasis.bellDiag, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, BellPair.mul_vecMulVec_star_mul]
  have hvec : ∀ v : Symp (Fin (2 * m)) F2,
      vecMulVec ((unencodeMat m hm ⊗ₖ unencodeMat m hm) *ᵥ BellPair.pauliBell v)
        (star ((unencodeMat m hm ⊗ₖ unencodeMat m hm) *ᵥ BellPair.pauliBell v)) =
      vecMulVec (BellPair.pauliBell (unencodeSymp m hm v))
        (star (BellPair.pauliBell (unencodeSymp m hm v))) := by
    intro v
    obtain ⟨k, hk⟩ := exists_unencodeMat_conj_herm m hm v
    have hmul : (unencodeMat m hm ⊗ₖ unencodeMat m hm) *ᵥ BellPair.pauliBell v =
        Complex.I ^ k • BellPair.pauliBell (unencodeSymp m hm v) := by
      rw [BellPair.pauliBell, HermitianErrorBasis.bellVec, BellPair.kronecker_mulVec_bellOf,
        Pauli.hermBasis_op, hk, BellPair.bellOf_smul]
      rfl
    rw [hmul, star_smul]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hI := BellPair.star_I_pow_mul_self k
    linear_combination (BellPair.pauliBell (unencodeSymp m hm v) i *
      star (BellPair.pauliBell (unencodeSymp m hm v) j)) * hI
  simp only [BellPair.pauliBell] at hvec
  simp only [hvec]
  refine Fintype.sum_equiv (unencodeSympEquiv m hm) _ _ fun v => ?_
  simp only [Equiv.symm_apply_apply]
  rfl

/-- Unnormalized quantum state after bilateral measurement of `edGenerators m` post-selected on
trivial syndrome `0` (Def. `defn:ed-distillation`). -/
noncomputable def edPostSelState (m : ℕ) (p : Symp (Fin (2 * m)) F2 → ℝ) :
    Matrix ((Fin (2 * m) → F2) × (Fin (2 * m) → F2))
      ((Fin (2 * m) → F2) × (Fin (2 * m) → F2)) ℂ :=
  BellPair.syndromeProj (edGenerators m) 0 *
    (Pauli.hermBasis (Fin (2 * m))).bellDiag (fun v => (p v : ℂ)) *
    (BellPair.syndromeProj (edGenerators m) 0)ᴴ

/-- Acceptance probability of one error-detecting distillation round. -/
def edAcceptProb (m : ℕ) (p : Symp (Fin (2 * m)) F2 → ℝ) : ℝ :=
  ∑ v : Symp (Fin (2 * m)) F2, if StabCode.sympSyndrome (edGenerators m) v = 0 then p v else 0

theorem edAcceptProb_eq_trace (m : ℕ) (p : Symp (Fin (2 * m)) F2 → ℝ) :
    (edPostSelState m p).trace = (edAcceptProb m p : ℂ) := by
  rw [edPostSelState, BellPair.trace_syndromeProj_mul_bellDiag_mul, CosetDecoding.synProb,
    edAcceptProb]
  congr 1
  exact sum_congr rfl fun v _ => by
    by_cases h : StabCode.sympSyndrome (edGenerators m) v = 0 <;> simp [h]

/-- **Unencoded post-selected state:** after bilateral syndrome post-selection and bilateral CNOT
unencoding `U ⊗ U`, the Bell-diagonal weights vanish whenever either syndrome bit
`Symp.x w (2m - 2)` or `Symp.z w (2m - 1)` is nonzero. -/
theorem unencode_edPostSelState (m : ℕ) (hm : 1 ≤ m) (p : Symp (Fin (2 * m)) F2 → ℝ) :
    (unencodeMat m hm ⊗ₖ unencodeMat m hm) * edPostSelState m p *
      (unencodeMat m hm ⊗ₖ unencodeMat m hm)ᴴ =
      (Pauli.hermBasis (Fin (2 * m))).bellDiag fun w =>
        if Symp.x w ⟨2 * m - 2, by omega⟩ = 0 ∧ Symp.z w ⟨2 * m - 1, by omega⟩ = 0
        then (p ((unencodeSympEquiv m hm).symm w) : ℂ) else 0 := by
  rw [edPostSelState, BellPair.syndromeProj_mul_bellDiag_mul, unencodeMat_kronecker_bellDiag]
  congr 1
  funext w
  let v := (unencodeSympEquiv m hm).symm w
  have hvw : unencodeSymp m hm v = w := (unencodeSympEquiv m hm).apply_symm_apply w
  have hwx : Symp.x w ⟨2 * m - 2, by omega⟩ = ∑ i, Symp.x v i := by
    rw [← hvw]; simp [unencodeSymp, unencodeMap]
  have hwz : Symp.z w ⟨2 * m - 1, by omega⟩ = ∑ i, Symp.z v i := by
    rw [← hvw]
    simp [unencodeSymp, unencodeDual, show ¬ (2 * m - 1 < 2 * m - 2) by omega,
      show ¬ (2 * m - 1 = 2 * m - 2) by omega]
  have hiff : StabCode.sympSyndrome (edGenerators m) v = 0 ↔
      Symp.x w ⟨2 * m - 2, by omega⟩ = 0 ∧ Symp.z w ⟨2 * m - 1, by omega⟩ = 0 := by
    rw [sympSyndrome_edGenerators_eq_zero_iff, hwx, hwz, and_comm]
  simp only [v, hiff]

/-- The decoded `(2m - 2)`-pair logical Pauli label read off the first `2m - 2` pairs of
`unencodeSymp m hm v`. -/
def logicalLabel (m : ℕ) (hm : 1 ≤ m) (v : Symp (Fin (2 * m)) F2) :
    Symp (Fin (2 * m - 2)) F2 :=
  Symp.mk
    (fun j => Symp.x (unencodeSymp m hm v) ⟨j.val, by omega⟩)
    (fun j => Symp.z (unencodeSymp m hm v) ⟨j.val, by omega⟩)

theorem logicalLabel_zero (m : ℕ) (hm : 1 ≤ m) : logicalLabel m hm 0 = 0 := by
  apply Symp.ext_xz <;> funext j <;>
    simp [logicalLabel, unencodeSymp, unencodeMap, unencodeDual]

/-- A Pauli label `v` passes the `[[2m, 2m - 2, 2]]` check with zero logical output error iff `v`
lies in the stabilizer `hat` of `Zoo.Iceberg.code m`. -/
theorem mem_iceberg_hat_iff (m : ℕ) (hm : 1 ≤ m) (v : Symp (Fin (2 * m)) F2) :
    v ∈ (Zoo.Iceberg.code m).hat ↔
      StabCode.sympSyndrome (edGenerators m) v = 0 ∧ logicalLabel m hm v = 0 := by
  rw [Zoo.Iceberg.code, CSSCode.mem_hat_toStabCode, sympSyndrome_edGenerators_eq_zero_iff]
  constructor
  · rintro ⟨hx, hz⟩
    have hx' := Zoo.Iceberg.eq_zero_or_eq_one_of_mem hx
    have hz' := Zoo.Iceberg.eq_zero_or_eq_one_of_mem hz
    have hsum1 : ∑ _i : Fin (2 * m), (1 : F2) = 0 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; rw [show (2 : F2) = 0 from rfl, zero_mul]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases hz' with hz0 | hz1
      · rw [hz0]; simp
      · rw [hz1]; exact hsum1
    · rcases hx' with hx0 | hx1
      · rw [hx0]; simp
      · rw [hx1]; exact hsum1
    · apply Symp.ext_xz <;> funext j
      · simp only [logicalLabel, Symp.x_mk, unencodeSymp, unencodeMap, j.isLt, ↓reduceIte,
          map_zero, Pi.zero_apply]
        rcases hx' with hx0 | hx1
        · rw [hx0]; simp
        · rw [hx1]; exact F2.add_self 1
      · simp only [logicalLabel, Symp.z_mk, unencodeSymp, unencodeDual, j.isLt, ↓reduceIte,
          map_zero, Pi.zero_apply]
        rcases hz' with hz0 | hz1
        · rw [hz0]; simp
        · rw [hz1]; exact F2.add_self 1
  · rintro ⟨⟨hsumz, hsumx⟩, hlog⟩
    have hx_eq : ∀ j : Fin (2 * m - 2),
        Symp.x v ⟨j.val, by omega⟩ = Symp.x v ⟨2 * m - 1, by omega⟩ := by
      intro j
      have hj : Symp.x (logicalLabel m hm v) j = 0 := congrFun (congrArg Symp.x hlog) j
      simp only [logicalLabel, Symp.x_mk, unencodeSymp, unencodeMap, j.isLt, ↓reduceIte] at hj
      have := congrArg (· + Symp.x v ⟨2 * m - 1, by omega⟩) hj
      simpa [add_assoc, F2.add_self] using this
    have hz_eq : ∀ j : Fin (2 * m - 2),
        Symp.z v ⟨j.val, by omega⟩ = Symp.z v ⟨2 * m - 2, by omega⟩ := by
      intro j
      have hj : Symp.z (logicalLabel m hm v) j = 0 := congrFun (congrArg Symp.z hlog) j
      simp only [logicalLabel, Symp.z_mk, unencodeSymp, unencodeDual, j.isLt, ↓reduceIte] at hj
      have := congrArg (· + Symp.z v ⟨2 * m - 2, by omega⟩) hj
      simpa [add_assoc, F2.add_self] using this
    have hx_all : ∀ i : Fin (2 * m), Symp.x v i = Symp.x v ⟨2 * m - 1, by omega⟩ := by
      intro i
      have hiLt := i.isLt
      by_cases hi1 : i.val < 2 * m - 2
      · exact hx_eq ⟨i.val, hi1⟩
      · by_cases hi2 : i.val = 2 * m - 2
        · have hi : i = ⟨2 * m - 2, by omega⟩ := Fin.ext hi2
          rw [hi]
          rw [sum_fin_two_mul hm (Symp.x v)] at hsumx
          simp_rw [hx_eq, sum_const_even_f2, zero_add] at hsumx
          have := congrArg (· + Symp.x v ⟨2 * m - 1, by omega⟩) hsumx
          simpa [add_assoc, F2.add_self] using this
        · have hi : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (show i.val = 2 * m - 1 by omega)
          rw [hi]
    have hz_all : ∀ i : Fin (2 * m), Symp.z v i = Symp.z v ⟨2 * m - 2, by omega⟩ := by
      intro i
      have hiLt := i.isLt
      by_cases hi1 : i.val < 2 * m - 2
      · exact hz_eq ⟨i.val, hi1⟩
      · by_cases hi2 : i.val = 2 * m - 2
        · have hi : i = ⟨2 * m - 2, by omega⟩ := Fin.ext hi2
          rw [hi]
        · have hi : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (show i.val = 2 * m - 1 by omega)
          rw [hi]
          rw [sum_fin_two_mul hm (Symp.z v)] at hsumz
          simp_rw [hz_eq, sum_const_even_f2, zero_add] at hsumz
          have h1 := congrArg (· + Symp.z v ⟨2 * m - 2, by omega⟩) hsumz
          rw [add_comm (Symp.z v ⟨2 * m - 2, by omega⟩), add_assoc, F2.add_self, add_zero,
            zero_add] at h1
          exact h1
    constructor
    · change Symp.x v ∈ Zoo.Iceberg.classicalCode m
      rw [Zoo.Iceberg.classicalCode, Submodule.mem_span_singleton]
      exact ⟨Symp.x v ⟨2 * m - 1, by omega⟩, funext fun i => by simp [hx_all i]⟩
    · change Symp.z v ∈ Zoo.Iceberg.classicalCode m
      rw [Zoo.Iceberg.classicalCode, Submodule.mem_span_singleton]
      exact ⟨Symp.z v ⟨2 * m - 2, by omega⟩, funext fun i => by simp [hz_all i]⟩

/-- Unnormalized output Bell-diagonal mass on the `2m - 2` logical output pairs after tracing out
the two measured syndrome pairs. -/
def edOutMass (m : ℕ) (hm : 1 ≤ m) (p : Symp (Fin (2 * m)) F2 → ℝ)
    (u : Symp (Fin (2 * m - 2)) F2) : ℝ :=
  ∑ v : Symp (Fin (2 * m)) F2,
    if StabCode.sympSyndrome (edGenerators m) v = 0 ∧ logicalLabel m hm v = u then p v else 0

theorem sum_edOutMass (m : ℕ) (hm : 1 ≤ m) (p : Symp (Fin (2 * m)) F2 → ℝ) :
    ∑ u : Symp (Fin (2 * m - 2)) F2, edOutMass m hm p u = edAcceptProb m p := by
  unfold edOutMass edAcceptProb
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases hs : StabCode.sympSyndrome (edGenerators m) v = 0
  · simp [hs]
  · simp [hs]

open Classical in
/-- The unnormalized ideal output fidelity (`u = 0`, all `2m - 2` output pairs in `|Φ⁺⟩`) equals
the total input weight on the iceberg stabilizer `hat`. -/
theorem edOutMass_zero_eq_sum_mem_hat (m : ℕ) (hm : 1 ≤ m) (p : Symp (Fin (2 * m)) F2 → ℝ) :
    edOutMass m hm p 0 =
      ∑ v : Symp (Fin (2 * m)) F2, if v ∈ (Zoo.Iceberg.code m).hat then p v else 0 := by
  unfold edOutMass
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ (Zoo.Iceberg.code m).hat
  · rw [ite_eq_left hv, ite_eq_left ((mem_iceberg_hat_iff m hm v).1 hv)]
  · rw [ite_eq_right hv, ite_eq_right (mt (mem_iceberg_hat_iff m hm v).2 hv)]

/-- Unnormalized undetected logical-error mass (at least one of the `2m - 2` output pairs has an
error). -/
def edUndetectedMass (m : ℕ) (hm : 1 ≤ m) (p : Symp (Fin (2 * m)) F2 → ℝ) : ℝ :=
  ∑ u : Symp (Fin (2 * m - 2)) F2, if u ≠ 0 then edOutMass m hm p u else 0

/-- Conditional logical block error probability `1 - F_block` of one distillation round. -/
noncomputable def edCondErrProb (m : ℕ) (hm : 1 ≤ m) (p : Symp (Fin (2 * m)) F2 → ℝ) : ℝ :=
  edUndetectedMass m hm p / edAcceptProb m p

/-- Marginal single-pair Bell-diagonal distribution of output pair `j : Fin (2m - 2)` conditioned
on post-selection acceptance. -/
noncomputable def edPairOutDist (m : ℕ) (hm : 1 ≤ m) (p : Symp (Fin (2 * m)) F2 → ℝ)
    (j : Fin (2 * m - 2)) (e : F2 × F2) : ℝ :=
  (∑ u : Symp (Fin (2 * m - 2)) F2,
    if (Symp.x u j, Symp.z u j) = e then edOutMass m hm p u else 0) / edAcceptProb m p

theorem edOutMass_nonneg {m : ℕ} (hm : 1 ≤ m) {p : Symp (Fin (2 * m)) F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) (u : Symp (Fin (2 * m - 2)) F2) : 0 ≤ edOutMass m hm p u :=
  sum_nonneg fun v _ => by split_ifs <;> [exact hp v; exact le_rfl]

theorem edAcceptProb_ge_zero_weight {m : ℕ} {p : Symp (Fin (2 * m)) F2 → ℝ} (hp : ∀ v, 0 ≤ p v) :
    p 0 ≤ edAcceptProb m p := by
  unfold edAcceptProb
  have h0 : StabCode.sympSyndrome (edGenerators m) 0 = 0 := by
    rw [sympSyndrome_edGenerators_eq_zero_iff]; simp
  calc p 0 = (if StabCode.sympSyndrome (edGenerators m) 0 = 0 then p 0 else 0) := by simp [h0]
    _ ≤ ∑ v : Symp (Fin (2 * m)) F2,
          if StabCode.sympSyndrome (edGenerators m) v = 0 then p v else 0 :=
      single_le_sum (f := fun v : Symp (Fin (2 * m)) F2 =>
        if StabCode.sympSyndrome (edGenerators m) v = 0 then p v else 0)
        (fun v _ => by split_ifs <;> [exact hp v; exact le_rfl]) (mem_univ 0)

theorem edUndetectedMass_le_weight_ge_two {m : ℕ} (hm : 1 ≤ m) {p : Symp (Fin (2 * m)) F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) :
    edUndetectedMass m hm p ≤
      ∑ v : Symp (Fin (2 * m)) F2, if 2 ≤ (errorSupp v).card then p v else 0 := by
  have hrewrite : edUndetectedMass m hm p =
      ∑ v : Symp (Fin (2 * m)) F2,
        if StabCode.sympSyndrome (edGenerators m) v = 0 ∧ logicalLabel m hm v ≠ 0
        then p v else 0 := by
    unfold edUndetectedMass edOutMass
    have : ∀ u : Symp (Fin (2 * m - 2)) F2,
        (if u ≠ 0 then ∑ v : Symp (Fin (2 * m)) F2,
          if StabCode.sympSyndrome (edGenerators m) v = 0 ∧ logicalLabel m hm v = u
          then p v else 0 else 0) =
        ∑ v : Symp (Fin (2 * m)) F2,
          if StabCode.sympSyndrome (edGenerators m) v = 0 ∧ logicalLabel m hm v = u ∧ u ≠ 0
          then p v else 0 := by
      intro u
      by_cases hu : u ≠ 0 <;> simp [hu]
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases hs : StabCode.sympSyndrome (edGenerators m) v = 0
    · by_cases hl : logicalLabel m hm v ≠ 0
      · rw [ite_eq_left ⟨hs, hl⟩, sum_eq_single (logicalLabel m hm v)]
        · simp [hs, hl]
        · intro u _ hu; simp [Ne.symm hu]
        · simp
      · push Not at hl
        rw [ite_eq_right (fun h => h.2 hl)]
        exact sum_eq_zero fun u _ => by
          by_cases hu : u = 0
          · simp [hu]
          · simp [hl, Ne.symm hu]
    · simp [hs]
  rw [hrewrite]
  refine sum_le_sum fun v _ => ?_
  by_cases hcond : StabCode.sympSyndrome (edGenerators m) v = 0 ∧ logicalLabel m hm v ≠ 0
  · rw [ite_eq_left hcond]
    have hge2 : 2 ≤ (errorSupp v).card := by
      by_contra hlt
      have hcases : (errorSupp v).card = 0 ∨ (errorSupp v).card = 1 := by omega
      rcases hcases with h0 | h1
      · have hv0 : v = 0 := (errorSupp_eq_empty_iff v).1 (Finset.card_eq_zero.1 h0)
        exact hcond.2 (by rw [hv0, logicalLabel_zero])
      · exact sympSyndrome_edGenerators_ne_zero_of_card_eq_one h1 hcond.1
    rw [ite_eq_left hge2]
  · rw [ite_eq_right hcond]
    split_ifs <;> [exact hp v; exact le_rfl]

/-- **General Bell-diagonal error-detection bound:** for any Bell-diagonal input `p` on `2m`
Bell pairs with `p 0 > 0`, the conditional logical block error probability is at most
`Pr[|E| ≥ 2] / p 0`. -/
theorem edCondErrProb_le {m : ℕ} (hm : 1 ≤ m) {p : Symp (Fin (2 * m)) F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp0 : 0 < p 0) :
    edCondErrProb m hm p ≤
      (∑ v : Symp (Fin (2 * m)) F2, if 2 ≤ (errorSupp v).card then p v else 0) / p 0 := by
  unfold edCondErrProb
  have hacc : p 0 ≤ edAcceptProb m p := edAcceptProb_ge_zero_weight hp
  have hund_nn : 0 ≤ edUndetectedMass m hm p :=
    sum_nonneg fun u _ => by split_ifs <;> [exact edOutMass_nonneg hm hp u; exact le_rfl]
  calc edUndetectedMass m hm p / edAcceptProb m p
      ≤ edUndetectedMass m hm p / p 0 := div_le_div_of_nonneg_left hund_nn hp0 hacc
    _ ≤ _ := div_le_div_of_nonneg_right (edUndetectedMass_le_weight_ge_two hm hp) hp0.le

theorem edPairOutDist_nonneg {m : ℕ} (hm : 1 ≤ m) {p : Symp (Fin (2 * m)) F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp0 : 0 < p 0) (j : Fin (2 * m - 2)) (e : F2 × F2) :
    0 ≤ edPairOutDist m hm p j e := by
  unfold edPairOutDist
  have hacc : 0 < edAcceptProb m p := hp0.trans_le (edAcceptProb_ge_zero_weight hp)
  exact div_nonneg
    (sum_nonneg fun u _ => by split_ifs <;> [exact edOutMass_nonneg hm hp u; exact le_rfl])
    hacc.le

theorem sum_edPairOutDist {m : ℕ} (hm : 1 ≤ m) {p : Symp (Fin (2 * m)) F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp0 : 0 < p 0) (j : Fin (2 * m - 2)) :
    ∑ e : F2 × F2, edPairOutDist m hm p j e = 1 := by
  unfold edPairOutDist
  rw [← sum_div, sum_comm]
  have hinner : ∀ u : Symp (Fin (2 * m - 2)) F2,
      (∑ e : F2 × F2, if (Symp.x u j, Symp.z u j) = e then edOutMass m hm p u else 0) =
        edOutMass m hm p u := fun u => by
    rw [Finset.sum_ite_eq]; simp
  simp_rw [hinner, sum_edOutMass]
  have hacc : 0 < edAcceptProb m p := hp0.trans_le (edAcceptProb_ge_zero_weight hp)
  exact div_self hacc.ne'

/-- Every output pair `j` of the `2m - 2` distilled pairs has marginal infidelity at most the
conditional block error probability `edCondErrProb`. -/
theorem one_sub_edPairOutDist_zero_le {m : ℕ} (hm : 1 ≤ m) {p : Symp (Fin (2 * m)) F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp0 : 0 < p 0) (j : Fin (2 * m - 2)) :
    1 - edPairOutDist m hm p j (0, 0) ≤ edCondErrProb m hm p := by
  have hacc : 0 < edAcceptProb m p := hp0.trans_le (edAcceptProb_ge_zero_weight hp)
  have hsum : edAcceptProb m p = edOutMass m hm p 0 + edUndetectedMass m hm p := by
    rw [← sum_edOutMass m hm p, edUndetectedMass]
    rw [← add_sum_erase _ _ (mem_univ (0 : Symp (Fin (2 * m - 2)) F2))]
    congr 1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext u; simp
  have hle : edOutMass m hm p 0 ≤
      ∑ u : Symp (Fin (2 * m - 2)) F2,
        if (Symp.x u j, Symp.z u j) = (0, 0) then edOutMass m hm p u else 0 := by
    calc edOutMass m hm p 0 =
          (if (Symp.x (0 : Symp (Fin (2 * m - 2)) F2) j, Symp.z (0 : Symp (Fin (2 * m - 2)) F2) j)
            = (0, 0) then edOutMass m hm p 0 else 0) := by simp
      _ ≤ ∑ u : Symp (Fin (2 * m - 2)) F2,
            if (Symp.x u j, Symp.z u j) = (0, 0) then edOutMass m hm p u else 0 :=
        single_le_sum (f := fun u : Symp (Fin (2 * m - 2)) F2 =>
          if (Symp.x u j, Symp.z u j) = (0, 0) then edOutMass m hm p u else 0)
          (fun u _ => by split_ifs <;> [exact edOutMass_nonneg hm hp u; exact le_rfl]) (mem_univ 0)
  unfold edCondErrProb edPairOutDist
  have h1 : 1 - (∑ u : Symp (Fin (2 * m - 2)) F2,
      if (Symp.x u j, Symp.z u j) = (0, 0) then edOutMass m hm p u else 0) / edAcceptProb m p =
      (edAcceptProb m p - ∑ u : Symp (Fin (2 * m - 2)) F2,
        if (Symp.x u j, Symp.z u j) = (0, 0) then edOutMass m hm p u else 0) /
        edAcceptProb m p := by
    field_simp
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) hacc.le

/-- **Quantum single-round distillation bounds on independent noisy Bell pairs**
(arXiv:2408.15936, Props. `prop:ed-distillation-error-rate` and `prop:ed-overhead`):
given `2m ≥ 4` independent Bell-diagonal pairs whose per-pair infidelities are each at most
`r ≤ 1 / (4m)`, the quantum `[[2m, 2m - 2, 2]]` iceberg distillation round satisfies:
1. acceptance probability `edAcceptProb m (pauliProdDist q) ≥ (1 - r)^{2m}`,
2. block infidelity `edCondErrProb ≤ probAtLeastTwo r (2m) / (1 - r)^{2m} ≤ (2mr / (1 - r))²`,
3. every output pair's marginal infidelity `≤ probAtLeastTwo r (2m) / (1 - r)^{2m}`,
4. expected Bell-pair overhead `≤ (3 · 2m · r + 1) · 2m / (2m - 2)`. -/
theorem ed_round_bounds_of_prod {m : ℕ} (hm : 2 ≤ m) {q : Fin (2 * m) → F2 × F2 → ℝ}
    (hq_nn : ∀ i e, 0 ≤ q i e) (hq_sum : ∀ i, ∑ e : F2 × F2, q i e = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (2 * ((2 * m : ℕ) : ℝ)))
    (herr : ∀ i, 1 - q i (0, 0) ≤ r) :
    let p := pauliProdDist q
    let hm1 : 1 ≤ m := by omega
    (1 - r) ^ (2 * m) ≤ edAcceptProb m p ∧
    edCondErrProb m hm1 p ≤ probAtLeastTwo r (2 * m) / (1 - r) ^ (2 * m) ∧
    probAtLeastTwo r (2 * m) / (1 - r) ^ (2 * m) ≤ ((2 * m : ℕ) * r / (1 - r)) ^ 2 ∧
    (∀ j : Fin (2 * m - 2), 1 - edPairOutDist m hm1 p j (0, 0) ≤
      probAtLeastTwo r (2 * m) / (1 - r) ^ (2 * m)) ∧
    1 / edAcceptProb m p * ((2 * m : ℝ) / (2 * m - 2)) ≤
      (3 * (2 * m : ℝ) * r + 1) * ((2 * m : ℝ) / (2 * m - 2)) := by
  intro p hm1
  have hm4 : 4 ≤ 2 * m := by omega
  have hr1 : r < 1 := by
    have h4 : (4 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hm4
    have hden : (0 : ℝ) < 2 * ((2 * m : ℕ) : ℝ) := by positivity
    exact hr.trans_lt (by rw [div_lt_one hden]; linarith)
  have h1r : 0 < 1 - r := by linarith
  have hq0_ge : ∀ i, 1 - r ≤ q i (0, 0) := fun i => by linarith [herr i]
  have hp0_ge : (1 - r) ^ (2 * m) ≤ p 0 := by
    change (1 - r) ^ (2 * m) ≤ pauliProdDist q 0
    rw [pauliProdDist_zero]
    calc (1 - r) ^ (2 * m) = ∏ _i : Fin (2 * m), (1 - r) := by simp
      _ ≤ ∏ i : Fin (2 * m), q i (0, 0) := by gcongr with i _; exact hq0_ge i
  have hp0_pos : 0 < p 0 := (pow_pos h1r (2 * m)).trans_le hp0_ge
  have hp_nn : ∀ v, 0 ≤ p v := pauliProdDist_nonneg hq_nn
  have hacc : (1 - r) ^ (2 * m) ≤ edAcceptProb m p :=
    hp0_ge.trans (edAcceptProb_ge_zero_weight hp_nn)
  have hsite0 : ∀ i, 0 ≤ 1 - q i (0, 0) := fun i => by
    have : q i (0, 0) ≤ ∑ e : F2 × F2, q i e :=
      single_le_sum (fun e _ => hq_nn i e) (mem_univ (0, 0))
    linarith [hq_sum i]
  have hge2_le : (∑ v : Symp (Fin (2 * m)) F2, if 2 ≤ (errorSupp v).card then p v else 0) ≤
      probAtLeastTwo r (2 * m) := by
    let f : Finset (Fin (2 * m)) → ℝ := fun S => if 2 ≤ S.card then 1 else 0
    have hf : Monotone f := by
      intro A B hAB
      dsimp [f]
      have hcard := Finset.card_le_card hAB
      split_ifs with hA hB
      · exact le_rfl
      · exact absurd (hA.trans hcard) hB
      · norm_num
      · exact le_rfl
    have hlhs : (∑ v : Symp (Fin (2 * m)) F2, if 2 ≤ (errorSupp v).card then p v else 0) =
        ∑ v : Symp (Fin (2 * m)) F2, f (errorSupp v) * p v :=
      sum_congr rfl fun v _ => by dsimp [f]; split_ifs <;> simp
    rw [hlhs, sum_pauliProdDist_errorSupp hq_sum f]
    have hdom := prodBern_stochDom_of_le hsite0 (fun _ => hr1.le) herr hf
    refine hdom.trans_eq ?_
    unfold probAtLeastTwo
    rw [Finset.sum_filter]
    refine sum_congr rfl fun S _ => ?_
    rw [prodBern_const]
    dsimp [f]; split_ifs <;> simp
  have hcond : edCondErrProb m hm1 p ≤ probAtLeastTwo r (2 * m) / (1 - r) ^ (2 * m) := by
    refine (edCondErrProb_le hm1 hp_nn hp0_pos).trans ?_
    have hge2_nn : 0 ≤ ∑ v : Symp (Fin (2 * m)) F2, if 2 ≤ (errorSupp v).card then p v else 0 :=
      sum_nonneg fun v _ => by split_ifs <;> [exact hp_nn v; exact le_rfl]
    calc (∑ v : Symp (Fin (2 * m)) F2, if 2 ≤ (errorSupp v).card then p v else 0) / p 0
        ≤ (∑ v : Symp (Fin (2 * m)) F2, if 2 ≤ (errorSupp v).card then p v else 0) /
            (1 - r) ^ (2 * m) := div_le_div_of_nonneg_left hge2_nn (pow_pos h1r _) hp0_ge
      _ ≤ probAtLeastTwo r (2 * m) / (1 - r) ^ (2 * m) :=
          div_le_div_of_nonneg_right hge2_le (pow_pos h1r _).le
  have hdiv := probAtLeastTwo_div_le hm4 hr0 hr
  have hover := ed_overhead_le hm4 hr0
    (hr.trans (by
      have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith))
    (pf := 1 - edAcceptProb m p) (by linarith)
  refine ⟨hacc, hcond, hdiv,
    fun j => (one_sub_edPairOutDist_zero_le hm1 hp_nn hp0_pos j).trans hcond, ?_⟩
  simpa [sub_sub_cancel, Nat.cast_mul, Nat.cast_ofNat] using hover

end QuantumProtocol

/-! ## Part 4: Unconditional concatenated protocol (Thm. `thm:constant-overhead`) -/

section ConcatenatedProtocol

private theorem two_mul_sq_ge_two (ℓ : ℕ) : 2 ≤ 2 * (ℓ + 1) ^ 2 := by
  have : 1 ≤ (ℓ + 1) ^ 2 := Nat.one_le_pow 2 (ℓ + 1) (by omega)
  omega

private theorem two_mul_sq_ge_one (ℓ : ℕ) : 1 ≤ 2 * (ℓ + 1) ^ 2 :=
  le_trans (by omega) (two_mul_sq_ge_two ℓ)

private theorem two_mul_two_mul_sq_sub_pos (ℓ : ℕ) : 0 < 2 * (2 * (ℓ + 1) ^ 2) - 2 := by
  have := two_mul_sq_ge_two ℓ; omega

/-- The recursive single-pair Bell-diagonal quantum state produced at level `ℓ` of Pattison et al.'s
concatenated `[[4(ℓ+1)², 4(ℓ+1)² - 2, 2]]` protocol starting from raw Bell-diagonal pairs `q₀`. -/
noncomputable def concatDist (q₀ : F2 × F2 → ℝ) : ℕ → F2 × F2 → ℝ
  | 0 => q₀
  | ℓ + 1 =>
      edPairOutDist (2 * (ℓ + 1) ^ 2) (two_mul_sq_ge_one ℓ)
        (pauliProdDist (fun _ => concatDist q₀ ℓ)) ⟨0, two_mul_two_mul_sq_sub_pos ℓ⟩

@[simp] theorem concatDist_zero (q₀ : F2 × F2 → ℝ) : concatDist q₀ 0 = q₀ := rfl

/-- Exact single-pair infidelity `1 - ⟨Φ⁺| ρ_ℓ |Φ⁺⟩` of the level-`ℓ` quantum output pair. -/
noncomputable def concatErrRate (q₀ : F2 × F2 → ℝ) (ℓ : ℕ) : ℝ :=
  1 - concatDist q₀ ℓ (0, 0)

/-- Exact quantum post-selection acceptance probability at level `ℓ + 1` (`n_{ℓ+1} = 4(ℓ+1)²`). -/
noncomputable def concatAcceptProb (q₀ : F2 × F2 → ℝ) (ℓ : ℕ) : ℝ :=
  edAcceptProb (2 * (ℓ + 1) ^ 2) (pauliProdDist (fun _ => concatDist q₀ ℓ))

/-- Exact full-block logical error probability of all `4(ℓ+1)² - 2` output pairs at
level `ℓ + 1`. -/
noncomputable def concatBlockErr (q₀ : F2 × F2 → ℝ) (ℓ : ℕ) : ℝ :=
  edCondErrProb (2 * (ℓ + 1) ^ 2) (two_mul_sq_ge_one ℓ)
    (pauliProdDist (fun _ => concatDist q₀ ℓ))

private theorem concat_valid_and_step {q₀ : F2 × F2 → ℝ} (hq_nn : ∀ e, 0 ≤ q₀ e)
    (hq_sum : ∑ e : F2 × F2, q₀ e = 1) (hp0 : 1 - q₀ (0, 0) ≤ 1 / 2000) :
    ∀ ℓ : ℕ,
      (∀ e, 0 ≤ concatDist q₀ ℓ e) ∧
      (∑ e : F2 × F2, concatDist q₀ ℓ e = 1) ∧
      concatErrRate q₀ ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) ∧
      concatErrRate q₀ ℓ ≤ (544 * concatErrRate q₀ 0) ^ 2 ^ ℓ / 34 ∧
      (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) ≤ concatAcceptProb q₀ ℓ ∧
      concatBlockErr q₀ ℓ ≤
        probAtLeastTwo (concatErrRate q₀ ℓ) (4 * (ℓ + 1) ^ 2) /
          (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) ∧
      concatErrRate q₀ (ℓ + 1) ≤
        probAtLeastTwo (concatErrRate q₀ ℓ) (4 * (ℓ + 1) ^ 2) /
          (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) := by
  have hstep_from_valid : ∀ ℓ : ℕ,
      (∀ e, 0 ≤ concatDist q₀ ℓ e) →
      (∑ e : F2 × F2, concatDist q₀ ℓ e = 1) →
      concatErrRate q₀ ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) →
      (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) ≤ concatAcceptProb q₀ ℓ ∧
      concatBlockErr q₀ ℓ ≤
        probAtLeastTwo (concatErrRate q₀ ℓ) (4 * (ℓ + 1) ^ 2) /
          (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) ∧
      concatErrRate q₀ (ℓ + 1) ≤
        probAtLeastTwo (concatErrRate q₀ ℓ) (4 * (ℓ + 1) ^ 2) /
          (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) ∧
      (∀ e, 0 ≤ concatDist q₀ (ℓ + 1) e) ∧
      (∑ e : F2 × F2, concatDist q₀ (ℓ + 1) e = 1) := by
    intro ℓ hnn hsum herr
    have hm2 : 2 ≤ 2 * (ℓ + 1) ^ 2 := two_mul_sq_ge_two ℓ
    have h4eq : 2 * (2 * (ℓ + 1) ^ 2) = 4 * (ℓ + 1) ^ 2 := by ring
    have hr0 : 0 ≤ concatErrRate q₀ ℓ := by
      unfold concatErrRate
      have : concatDist q₀ ℓ (0, 0) ≤ ∑ e, concatDist q₀ ℓ e :=
        single_le_sum (fun e _ => hnn e) (mem_univ (0, 0))
      linarith
    have hr_bd : concatErrRate q₀ ℓ ≤ 1 / (2 * ((2 * (2 * (ℓ + 1) ^ 2) : ℕ) : ℝ)) := by
      refine herr.trans (le_of_eq ?_)
      push_cast; ring_nf
    obtain ⟨hacc, hblk, _, hpair, _⟩ := ed_round_bounds_of_prod (m := 2 * (ℓ + 1) ^ 2) hm2
      (q := fun _ => concatDist q₀ ℓ) (fun _ e => hnn e) (fun _ => hsum) hr0 hr_bd (fun _ => le_rfl)
    have h1r : 0 < 1 - concatErrRate q₀ ℓ := by
      have : (1 : ℝ) ≤ (ℓ + 1 : ℕ) := by exact_mod_cast (show 1 ≤ ℓ + 1 by omega)
      have h8 : (1 : ℝ) / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hp0_pos :
        0 < pauliProdDist (fun _ : Fin (2 * (2 * (ℓ + 1) ^ 2)) => concatDist q₀ ℓ) 0 := by
      rw [pauliProdDist_zero]
      exact prod_pos fun _ _ => by unfold concatErrRate at h1r; linarith
    have hacc' : (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) ≤ concatAcceptProb q₀ ℓ := by
      simpa only [concatAcceptProb, h4eq] using hacc
    have hblk' : concatBlockErr q₀ ℓ ≤
        probAtLeastTwo (concatErrRate q₀ ℓ) (4 * (ℓ + 1) ^ 2) /
          (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) := by
      simpa only [concatBlockErr, h4eq] using hblk
    have hpair' : concatErrRate q₀ (ℓ + 1) ≤
        probAtLeastTwo (concatErrRate q₀ ℓ) (4 * (ℓ + 1) ^ 2) /
          (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) := by
      have := hpair ⟨0, two_mul_two_mul_sq_sub_pos ℓ⟩
      simpa only [concatErrRate, concatDist, h4eq] using this
    refine ⟨hacc', hblk', hpair', ?_, ?_⟩
    · intro e
      exact edPairOutDist_nonneg _ (pauliProdDist_nonneg fun _ => hnn) hp0_pos _ e
    · exact sum_edPairOutDist _ (pauliProdDist_nonneg fun _ => hnn) hp0_pos _
  have hprefix : ∀ N : ℕ, ∀ ℓ ≤ N,
      (∀ e, 0 ≤ concatDist q₀ ℓ e) ∧
      (∑ e : F2 × F2, concatDist q₀ ℓ e = 1) ∧
      concatErrRate q₀ ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) := by
    intro N
    induction N with
    | zero =>
      intro ℓ hℓ
      have h0 : ℓ = 0 := by omega
      subst h0
      refine ⟨hq_nn, hq_sum, ?_⟩
      change 1 - q₀ (0, 0) ≤ 1 / (8 * ((0 + 1 : ℕ) : ℝ) ^ 2)
      norm_num; linarith
    | succ N ih =>
      obtain ⟨hnnN, hsumN, herrN⟩ := ih N le_rfl
      obtain ⟨_, _, _, hnnS, hsumS⟩ := hstep_from_valid N hnnN hsumN herrN
      let pN : ℕ → ℝ := fun ℓ => if ℓ ≤ N + 1 then concatErrRate q₀ ℓ else 0
      have hpN_nn : ∀ ℓ, 0 ≤ pN ℓ := by
        intro ℓ
        dsimp [pN]
        split_ifs with hℓ
        · have hpair_valid : (∀ e, 0 ≤ concatDist q₀ ℓ e) ∧ ∑ e, concatDist q₀ ℓ e = 1 := by
            rcases Nat.lt_or_eq_of_le hℓ with hlt | rfl
            · exact ⟨(ih ℓ (by omega)).1, (ih ℓ (by omega)).2.1⟩
            · exact ⟨hnnS, hsumS⟩
          unfold concatErrRate
          have : concatDist q₀ ℓ (0, 0) ≤ ∑ e, concatDist q₀ ℓ e :=
            single_le_sum (fun e _ => hpair_valid.1 e) (mem_univ (0, 0))
          linarith [hpair_valid.2]
        · exact le_rfl
      have hpN_0 : pN 0 ≤ 1 / 2000 := by simpa [pN, concatErrRate] using hp0
      have hpN_rec : ∀ ℓ : ℕ, pN ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) →
          pN (ℓ + 1) ≤ probAtLeastTwo (pN ℓ) (4 * (ℓ + 1) ^ 2) /
            (1 - pN ℓ) ^ (4 * (ℓ + 1) ^ 2) := by
        intro ℓ hle
        by_cases hℓ : ℓ ≤ N
        · have hℓ1 : ℓ + 1 ≤ N + 1 := by omega
          have hℓ0 : ℓ ≤ N + 1 := by omega
          simp only [pN, hℓ0, hℓ1, ↓reduceIte] at hle ⊢
          exact (hstep_from_valid ℓ (ih ℓ hℓ).1 (ih ℓ hℓ).2.1 hle).2.2.1
        · have hnot : ¬ ℓ + 1 ≤ N + 1 := by omega
          simp only [pN, hnot, ↓reduceIte]
          have hp_lt : pN ℓ < 1 := by
            have h1 : (1 : ℝ) ≤ (ℓ + 1 : ℕ) := by exact_mod_cast (show 1 ≤ ℓ + 1 by omega)
            have h8 : (1 : ℝ) / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            linarith
          have hnum_nn : 0 ≤ probAtLeastTwo (pN ℓ) (4 * (ℓ + 1) ^ 2) :=
            sum_nonneg fun S _ => mul_nonneg (pow_nonneg (hpN_nn ℓ) _)
              (pow_nonneg (sub_nonneg.2 hp_lt.le) _)
          exact div_nonneg hnum_nn (pow_nonneg (sub_nonneg.2 hp_lt.le) _)
      have herrS : concatErrRate q₀ (N + 1) ≤ 1 / (8 * ((N + 1 + 1 : ℕ) : ℝ) ^ 2) := by
        simpa [pN] using (levelError_le pN hpN_nn hpN_0 hpN_rec (N + 1)).2
      intro ℓ hℓ
      rcases Nat.lt_or_eq_of_le hℓ with hlt | rfl
      · exact ih ℓ (by omega)
      · exact ⟨hnnS, hsumS, herrS⟩
  have hnn_all : ∀ ℓ, 0 ≤ concatErrRate q₀ ℓ := fun ℓ => by
    obtain ⟨hnn, hsum, _⟩ := hprefix ℓ ℓ le_rfl
    unfold concatErrRate
    have : concatDist q₀ ℓ (0, 0) ≤ ∑ e, concatDist q₀ ℓ e :=
      single_le_sum (fun e _ => hnn e) (mem_univ (0, 0))
    linarith
  have hrec_all : ∀ ℓ : ℕ, concatErrRate q₀ ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) →
      concatErrRate q₀ (ℓ + 1) ≤ probAtLeastTwo (concatErrRate q₀ ℓ) (4 * (ℓ + 1) ^ 2) /
        (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) := fun ℓ hle =>
    (hstep_from_valid ℓ (hprefix ℓ ℓ le_rfl).1 (hprefix ℓ ℓ le_rfl).2.1 hle).2.2.1
  intro ℓ
  obtain ⟨hnn, hsum, herr⟩ := hprefix ℓ ℓ le_rfl
  obtain ⟨hdec, _⟩ := levelError_le (concatErrRate q₀) hnn_all hp0 hrec_all ℓ
  obtain ⟨hacc, hblk, hpair, _, _⟩ := hstep_from_valid ℓ hnn hsum herr
  exact ⟨hnn, hsum, herr, hdec, hacc, hblk, hpair⟩

/-- **Unconditional Thm. `thm:constant-overhead`, Property 1** (arXiv:2408.15936):
for any raw Bell-diagonal input `q₀` with initial infidelity `p₀ = 1 - q₀(0,0) ≤ 1/2000`,
the recursive quantum `[[4(ℓ+1)², 4(ℓ+1)² - 2, 2]]` iceberg distillation protocol satisfies
`concatErrRate q₀ ℓ ≤ (544 p₀)^{2^ℓ} / 34` and `concatErrRate q₀ ℓ ≤ 1 / (8(ℓ+1)²)` at every
level `ℓ`, with no per-level recurrence hypothesis. -/
theorem concat_levelError_le {q₀ : F2 × F2 → ℝ} (hq_nn : ∀ e, 0 ≤ q₀ e)
    (hq_sum : ∑ e : F2 × F2, q₀ e = 1) (hp0 : 1 - q₀ (0, 0) ≤ 1 / 2000) (ℓ : ℕ) :
    concatErrRate q₀ ℓ ≤ (544 * concatErrRate q₀ 0) ^ 2 ^ ℓ / 34 ∧
      concatErrRate q₀ ℓ ≤ 1 / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) := by
  have h := concat_valid_and_step hq_nn hq_sum hp0 ℓ
  exact ⟨h.2.2.2.1, h.2.2.1⟩

/-- **Full-block doubly exponential infidelity decay** of the `(4(ℓ+1)² - 2)`-pair output block
at level `ℓ + 1` of the concatenated quantum protocol. -/
theorem concat_blockErr_le {q₀ : F2 × F2 → ℝ} (hq_nn : ∀ e, 0 ≤ q₀ e)
    (hq_sum : ∑ e : F2 × F2, q₀ e = 1) (hp0 : 1 - q₀ (0, 0) ≤ 1 / 2000) (ℓ : ℕ) :
    concatBlockErr q₀ ℓ ≤ (544 * concatErrRate q₀ 0) ^ 2 ^ (ℓ + 1) / 34 := by
  have hℓ := concat_valid_and_step hq_nn hq_sum hp0 ℓ
  have hnn_all : ∀ k, 0 ≤ concatErrRate q₀ k := fun k => by
    have hk := concat_valid_and_step hq_nn hq_sum hp0 k
    unfold concatErrRate
    have : concatDist q₀ k (0, 0) ≤ ∑ e, concatDist q₀ k e :=
      single_le_sum (fun e _ => hk.1 e) (mem_univ (0, 0))
    linarith [hk.2.1]
  have hrec_all : ∀ k : ℕ, concatErrRate q₀ k ≤ 1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) →
      concatErrRate q₀ (k + 1) ≤ probAtLeastTwo (concatErrRate q₀ k) (4 * (k + 1) ^ 2) /
        (1 - concatErrRate q₀ k) ^ (4 * (k + 1) ^ 2) := fun k _ =>
    (concat_valid_and_step hq_nn hq_sum hp0 k).2.2.2.2.2.2
  let pB : ℕ → ℝ := fun k => if k = ℓ + 1 then concatBlockErr q₀ ℓ else concatErrRate q₀ k
  have hpB_nn : ∀ k, 0 ≤ pB k := fun k => by
    dsimp [pB]
    split_ifs with hk
    · unfold concatBlockErr edCondErrProb
      have hacc_pos : 0 < concatAcceptProb q₀ ℓ := by
        have h1 : (1 : ℝ) ≤ (ℓ + 1 : ℕ) := by exact_mod_cast (show 1 ≤ ℓ + 1 by omega)
        have h8 : (1 : ℝ) / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hpos : 0 < (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) :=
          pow_pos (by linarith [hℓ.2.2.1]) _
        exact hpos.trans_le hℓ.2.2.2.2.1
      have hund_nn : 0 ≤ edUndetectedMass (2 * (ℓ + 1) ^ 2) (two_mul_sq_ge_one ℓ)
          (pauliProdDist fun _ => concatDist q₀ ℓ) :=
        sum_nonneg fun u _ => by
          split_ifs
          · exact edOutMass_nonneg _ (pauliProdDist_nonneg fun _ => hℓ.1) u
          · exact le_rfl
      exact div_nonneg hund_nn hacc_pos.le
    · exact hnn_all k
  have hpB_0 : pB 0 ≤ 1 / 2000 := by simpa [pB, concatErrRate] using hp0
  have hpB_rec : ∀ k : ℕ, pB k ≤ 1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) →
      pB (k + 1) ≤ probAtLeastTwo (pB k) (4 * (k + 1) ^ 2) / (1 - pB k) ^ (4 * (k + 1) ^ 2) := by
    intro k hle
    by_cases hk : k = ℓ
    · rw [hk] at hle ⊢
      have hne : ℓ ≠ ℓ + 1 := by omega
      simp only [pB, ↓reduceIte, hne] at hle ⊢
      exact hℓ.2.2.2.2.2.1
    · have hne1 : k + 1 ≠ ℓ + 1 := by omega
      by_cases hk2 : k = ℓ + 1
      · rw [hk2] at hle ⊢
        have hgt : concatErrRate q₀ (ℓ + 1) ≤ concatBlockErr q₀ ℓ := by
          have hm1 : 1 ≤ 2 * (ℓ + 1) ^ 2 := two_mul_sq_ge_one ℓ
          have hp0_pos :
              0 < pauliProdDist (fun _ : Fin (2 * (2 * (ℓ + 1) ^ 2)) => concatDist q₀ ℓ) 0 := by
            rw [pauliProdDist_zero]
            have h1 : (1 : ℝ) ≤ (ℓ + 1 : ℕ) := by exact_mod_cast (show 1 ≤ ℓ + 1 by omega)
            have h8 : (1 : ℝ) / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            exact prod_pos fun _ _ => by unfold concatErrRate at hℓ; linarith [hℓ.2.2.1]
          exact one_sub_edPairOutDist_zero_le hm1 (pauliProdDist_nonneg fun _ => hℓ.1) hp0_pos _
        have hne2 : ℓ + 1 + 1 ≠ ℓ + 1 := by omega
        simp only [pB, ↓reduceIte, hne2] at hle ⊢
        have hstep1 := hrec_all (ℓ + 1) (hgt.trans hle)
        have hmono_ratio : ∀ {a b : ℝ} {n : ℕ}, 0 ≤ a → a ≤ b → b < 1 →
            probAtLeastTwo a n / (1 - a) ^ n ≤ probAtLeastTwo b n / (1 - b) ^ n := by
          intro a b n ha hab hb1
          have h1a : 0 < 1 - a := by linarith
          have h1b : 0 < 1 - b := by linarith
          have hnum : probAtLeastTwo a n ≤ probAtLeastTwo b n := by
            let f : Finset (Fin n) → ℝ := fun S => if 2 ≤ S.card then 1 else 0
            have hf : Monotone f := by
              intro A B hAB; dsimp [f]
              have hcard := Finset.card_le_card hAB
              split_ifs with hA hB
              · exact le_rfl
              · exact absurd (hA.trans hcard) hB
              · norm_num
              · exact le_rfl
            have hdom := prodBern_stochDom_of_le (r₁ := fun _ : Fin n => a)
              (r₂ := fun _ : Fin n => b) (fun _ => ha) (fun _ => hb1.le) (fun _ => hab) hf
            have hrw : ∀ x : ℝ, ∑ S : Finset (Fin n), f S * prodBern (fun _ => x) S =
                probAtLeastTwo x n := fun x => by
              unfold probAtLeastTwo
              rw [Finset.sum_filter]
              refine sum_congr rfl fun S _ => by rw [prodBern_const]; dsimp [f]; split_ifs <;> simp
            rwa [hrw a, hrw b] at hdom
          have hden : (1 - b) ^ n ≤ (1 - a) ^ n := pow_le_pow_left₀ h1b.le (by linarith) n
          have hnn_a : 0 ≤ probAtLeastTwo a n :=
            sum_nonneg fun S _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg h1a.le _)
          calc probAtLeastTwo a n / (1 - a) ^ n
              ≤ probAtLeastTwo a n / (1 - b) ^ n :=
                div_le_div_of_nonneg_left hnn_a (pow_pos h1b n) hden
            _ ≤ probAtLeastTwo b n / (1 - b) ^ n :=
                div_le_div_of_nonneg_right hnum (pow_pos h1b n).le
        have hb1 : concatBlockErr q₀ ℓ < 1 := by
          have h1 : (1 : ℝ) ≤ (ℓ + 1 + 1 : ℕ) := by exact_mod_cast (show 1 ≤ ℓ + 2 by omega)
          have h8 : (1 : ℝ) / (8 * ((ℓ + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
        exact hstep1.trans (hmono_ratio (hnn_all (ℓ + 1)) hgt hb1)
      · simp only [pB, hk2, hne1, ↓reduceIte] at hle ⊢
        exact hrec_all k hle
  have hres := (levelError_le pB hpB_nn hpB_0 hpB_rec (ℓ + 1)).1
  have h0eq : pB 0 = concatErrRate q₀ 0 := by simp [pB]
  have h1eq : pB (ℓ + 1) = concatBlockErr q₀ ℓ := by simp [pB]
  rwa [h0eq, h1eq] at hres

/-- **Unconditional Thm. `thm:constant-overhead`, Property 2 (expected overhead `≤ 3`)**
(arXiv:2408.15936): for any raw Bell-diagonal input `q₀` with infidelity `≤ 1/2000`, the actual
quantum concatenated protocol has expected total Bell-pair overhead
`∏_{j < ℓ} (1 / concatAcceptProb q₀ j) · n_{j+1} / (n_{j+1} - 2) ≤ 3` uniformly in `ℓ`. -/
theorem concat_overhead_le_three {q₀ : F2 × F2 → ℝ} (hq_nn : ∀ e, 0 ≤ q₀ e)
    (hq_sum : ∑ e : F2 × F2, q₀ e = 1) (hp0 : 1 - q₀ (0, 0) ≤ 1 / 2000) (ℓ : ℕ) :
    (∏ j ∈ range ℓ,
      (1 / concatAcceptProb q₀ j) *
        ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2))) ≤ 3 := by
  have hnn_all : ∀ k, 0 ≤ concatErrRate q₀ k := fun k => by
    have hk := concat_valid_and_step hq_nn hq_sum hp0 k
    unfold concatErrRate
    have : concatDist q₀ k (0, 0) ≤ ∑ e, concatDist q₀ k e :=
      single_le_sum (fun e _ => hk.1 e) (mem_univ (0, 0))
    linarith [hk.2.1]
  have hrec_all : ∀ k : ℕ, concatErrRate q₀ k ≤ 1 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) →
      concatErrRate q₀ (k + 1) ≤ probAtLeastTwo (concatErrRate q₀ k) (4 * (k + 1) ^ 2) /
        (1 - concatErrRate q₀ k) ^ (4 * (k + 1) ^ 2) := fun k _ =>
    (concat_valid_and_step hq_nn hq_sum hp0 k).2.2.2.2.2.2
  have hprod_le :
      (∏ j ∈ range ℓ,
        (1 / concatAcceptProb q₀ j) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2))) ≤
      (∏ j ∈ range ℓ,
        (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * concatErrRate q₀ j + 1) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2))) := by
    have hnn_lhs : ∀ j : ℕ,
        0 ≤ (1 / concatAcceptProb q₀ j) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) := by
      intro j
      have hj := concat_valid_and_step hq_nn hq_sum hp0 j
      have h1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
      have h8 : (1 : ℝ) / (8 * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hacc_pos : 0 < concatAcceptProb q₀ j :=
        (pow_pos (by linarith [hj.2.2.1]) _).trans_le hj.2.2.2.2.1
      have hden : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2 := by nlinarith
      positivity
    have hterm_all : ∀ j : ℕ,
        (1 / concatAcceptProb q₀ j) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) ≤
        (3 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) * concatErrRate q₀ j + 1) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) := by
      intro j
      have hj := concat_valid_and_step hq_nn hq_sum hp0 j
      have hn4 : 4 ≤ 4 * (j + 1) ^ 2 := by have := two_mul_sq_ge_two j; omega
      have hinv : concatErrRate q₀ j ≤ 1 / ((4 * (j + 1) ^ 2 : ℕ) : ℝ) := by
        refine hj.2.2.1.trans ?_
        push_cast
        gcongr
        norm_num
      have h1 := ed_overhead_le hn4 (hnn_all j) hinv (pf := 1 - concatAcceptProb q₀ j)
        (by linarith [hj.2.2.2.2.1])
      simpa [sub_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
    induction ℓ with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ]
      exact mul_le_mul ih (hterm_all n) (hnn_lhs n)
        (prod_nonneg fun j _ => (hnn_lhs j).trans (hterm_all j))
  exact hprod_le.trans (overhead_le_three (concatErrRate q₀) hnn_all hp0 hrec_all ℓ)

/-- **Unconditional Thm. `thm:constant-overhead`, Property 2 (expected yield `≥ 1/3`)**
(arXiv:2408.15936): the true quantum concatenated protocol has expected Bell-pair yield at least
`1/3`, uniformly in the concatenation level `ℓ`. -/
theorem concat_yield_ge_one_third {q₀ : F2 × F2 → ℝ} (hq_nn : ∀ e, 0 ≤ q₀ e)
    (hq_sum : ∑ e : F2 × F2, q₀ e = 1) (hp0 : 1 - q₀ (0, 0) ≤ 1 / 2000) (ℓ : ℕ) :
    (1 / 3 : ℝ) ≤
      (∏ j ∈ range ℓ,
        (1 / concatAcceptProb q₀ j) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)))⁻¹ := by
  have hpos :
      0 < ∏ j ∈ range ℓ,
        (1 / concatAcceptProb q₀ j) *
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2)) := by
    refine prod_pos fun j _ => ?_
    have hj := concat_valid_and_step hq_nn hq_sum hp0 j
    have h1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
    have h8 : (1 : ℝ) / (8 * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hacc_pos : 0 < concatAcceptProb q₀ j :=
      (pow_pos (by linarith [hj.2.2.1]) _).trans_le hj.2.2.2.2.1
    have hden : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 2 := by nlinarith
    positivity
  rw [one_div]
  exact inv_anti₀ hpos (concat_overhead_le_three hq_nn hq_sum hp0 ℓ)

/-- **Per-level retry stochastic dominance:** at every concatenation level `ℓ`, the quantum
protocol's retry-count distribution is stochastically dominated by the geometric distribution
with failure rate `1 - (1 - concatErrRate q₀ ℓ)^{4(ℓ+1)²}`. -/
theorem concat_retry_stochDom {q₀ : F2 × F2 → ℝ} (hq_nn : ∀ e, 0 ≤ q₀ e)
    (hq_sum : ∑ e : F2 × F2, q₀ e = 1) (hp0 : 1 - q₀ (0, 0) ≤ 1 / 2000) (ℓ : ℕ) :
    StochDomNat (attemptProb (1 - concatAcceptProb q₀ ℓ))
      (attemptProb (1 - (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2))) := by
  have hℓ := concat_valid_and_step hq_nn hq_sum hp0 ℓ
  have hacc_le_one : concatAcceptProb q₀ ℓ ≤ 1 := by
    unfold concatAcceptProb edAcceptProb
    calc ∑ v : Symp (Fin (2 * (2 * (ℓ + 1) ^ 2))) F2,
            (if StabCode.sympSyndrome (edGenerators (2 * (ℓ + 1) ^ 2)) v = 0
             then pauliProdDist (fun _ => concatDist q₀ ℓ) v else 0)
        ≤ ∑ v : Symp (Fin (2 * (2 * (ℓ + 1) ^ 2))) F2,
            pauliProdDist (fun _ => concatDist q₀ ℓ) v :=
          sum_le_sum fun v _ => by
            split_ifs
            · exact le_rfl
            · exact pauliProdDist_nonneg (fun _ => hℓ.1) v
      _ = 1 := sum_pauliProdDist (fun _ => hℓ.2.1)
  have h1 : (1 : ℝ) ≤ (ℓ + 1 : ℕ) := by exact_mod_cast (show 1 ≤ ℓ + 1 by omega)
  have h8 : (1 : ℝ) / (8 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpow_pos : 0 < (1 - concatErrRate q₀ ℓ) ^ (4 * (ℓ + 1) ^ 2) :=
    pow_pos (by linarith [hℓ.2.2.1]) _
  exact attemptProb_stochDomNat (by linarith) (by linarith [hℓ.2.2.2.2.1]) (by linarith)

end ConcatenatedProtocol

end BellDistillation
