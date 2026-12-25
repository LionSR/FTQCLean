/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Chain
import FTQCLean.FT.CircuitTV.FaultSets

/-!
# The observables and the logical operators of a chain of patches

The chain surgery of `FT/CircuitTV/Chain.lean` measures the data operators `chainLog d k`: for the
seam between the patches `j` and `j + 1`, the product `Z_j ⊗ Z_{j+1}` of the logical `Z` of patch
`j` (its last row) and of patch `j + 1` (its first row); for patch `j`, its logical `Z` (its first
row). Its detector error model has two kinds of logical operators of least weight.

* *Spacelike*: idle `X` faults on the first column of the first patch, `d` faults in one round. This
  column commutes with every check off the first seam, so the faults trigger no detector in round
  `0`, whose first outcomes on the seams are random, and in every round after the merge window of
  the first seam.
* *Timelike*: the readout errors of one check of seam `j` in all rounds of its merge window. The
  check is switched on at the start of the window and off at its end, so neither end is compared.

## Main definitions

* `TVChain.patchZ`: the span of the `Z`-checks of the patches.
* `TVChain.chainLog`: the measured operators.
* `TVChain.patchCol`: the first column of the first patch.
* `TVChain.seamCheck`: a check of a seam.

## Main results

* `TVChain.dReg_chainW_zero`: the observables measure `chainLog d k`.
* `TVChain.H_patchCol_zero`, `TVChain.H_patchCol_after`: the spacelike logicals.
* `TVChain.isLogical_roZSet_seamCheck`: the timelike logicals.
-/

open Finset Matrix FlatCircuit CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ}

/-! ### The measured operators -/

/-- The `Z`-stabilizers of the patches: the span of the checks off the seams. -/
def patchZ (d k : ℕ) : LinearCode F2 (RQ (chainR d k) d) :=
  Submodule.span F2 ((fun b => (rectSched (chainR d k) d).hZ b) '' {b | b ∉ chainRnd d k})

/-- The logical operators measured by the chain surgery: for seam `j + 1`, the product of the
last row of patch `j` and the first row of patch `j + 1` (the logical `Z_j ⊗ Z_{j+1}`); for patch
`j`, its first row (its logical `Z_j`). -/
def chainLog (d k : ℕ) : Fin k ⊕ Fin (k + 1) → RQ (chainR d k) d → F2
  | .inl j => zrow (chainR d k) d (sRow d (j.val + 1) - 1) +
      zrow (chainR d k) d (sRow d (j.val + 1) + 1)
  | .inr j => zrow (chainR d k) d (j.val * (d + 1))

/-- The checks of a seam in the first round of its merge multiply to `Z_j ⊗ Z_{j+1}`. -/
theorem zU_seam (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) (j : Fin k) :
    zU (S := chainSched d k T m0 m1)
      ⟨m0 (j.val + 1), by have := hM (j.val + 1) (by omega) (by omega); omega⟩
      (seamBand d k (j.val + 1)) = chainLog d k (.inl j) := by
  have h := hM (j.val + 1) (by omega) (by omega)
  have hsd := le_sRow (d := d) (j := j.val + 1) (by omega)
  have hsk := sRow_lt (d := d) (k := k) (j := j.val + 1) (by omega) (by omega)
  exact zU_band (fun x h1 h2 => chain_on (by omega) ⟨le_rfl, h.1⟩ (by omega) (by omega))
    (by omega) (by change _ < k * (d + 1) + d; omega)

/-- **The observables of the chain measure `chainLog d k`.** -/
theorem dReg_chainW_zero (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M)
    (o : Fin k ⊕ Fin (k + 1)) :
    dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0 = chainLog d k o := by
  rcases o with j | j
  · rw [chainW_inl hM, dReg_rMask, ite_eq_left (Nat.zero_le _), zU_seam hd hM]
  · exact dReg_obsRow _ _

theorem mem_dual_bot_chain (v : RQ (chainR d k) d → F2) :
    v ∈ (⊥ : LinearCode F2 (RQ (chainR d k) d)).dual :=
  LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- The observables of the chain are deterministic on every input, with no assumption on the data
code. -/
theorem chainW_detCond_bot (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M)
    (o : Fin k ⊕ Fin (k + 1)) :
    DetCond (S := chainSched d k T m0 m1) ⊥ (chainW d k T m0 m1 o) := by
  refine ⟨?_, mem_dual_bot_chain _, fun r a => ?_⟩
  · rcases o with j | j
    exacts [zSupp_rMask _ _, zSupp_obsRow _]
  · rcases o with j | j
    · rw [chainW_inl hM, dReg_rMask]
      split_ifs
      · rw [zU_seam hd hM, chainLog, dotProduct_add, cut_hX_dot_zrow, cut_hX_dot_zrow, add_zero]
      · exact dotProduct_zero _
    · rw [chainW, dReg_obsRow]
      exact cut_hX_dot_zrow r a _

/-- The kept comparisons of the chain are deterministic on the inputs of the patches. -/
theorem chainE_detCond : ∀ c ∉ chainE d k T m0 m1, DetCond (S := chainSched d k T m0 m1)
    (patchZ d k).dual (detRow c) :=
  cut_detCond (patchZ d k).dual fun b hb _ => by
    rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩

/-! ### The spacelike logical -/

/-- The part of column `j` below row `D`. -/
def xcolLow (R C D j : ℕ) : RQ R C → F2 := fun q => if q.2.val = j ∧ q.1.val < D then 1 else 0

/-- A `Z`-check not on row `D` (or with `D ≥ R`) meets the part of a column below row `D`
evenly. -/
theorem hZ_dotProduct_xcolLow {R C D : ℕ} (r : Fin (R + 1)) (c : Fin (C + 1)) (j : ℕ)
    (hr : r.val ≠ D ∨ R ≤ D) :
    (rectSched R C).hZ (finProdFinEquiv (r, c)) ⬝ᵥ xcolLow R C D j = 0 := by
  rw [hZ_dot_eq, Fin.sum_univ_four]
  simp only [rotZ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt,
    xcolLow]
  split_ifs <;> first | rfl | omega

/-- The checks off the seams do not touch the first seam row `d`. -/
theorem coordR_ne_of_not_mem_chainRnd {d k : ℕ} {b : Fin (rectSched (chainR d k) d).nZ}
    (hb : b ∉ chainRnd d k) : (coordR b).1.val ≠ d := by
  intro h
  apply hb
  rw [chainRnd, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp [zOff, seamOff, h]

/-- **The first column of the first patch commutes with the `Z`-checks of the patches.** -/
theorem xcolLow_mem_dual_patchZ (d k : ℕ) :
    xcolLow (chainR d k) d d 0 ∈ (patchZ d k).dual := by
  refine LinearCode.mem_dual.2 fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
    have h := coordR_ne_of_not_mem_chainRnd hb
    rw [coordR_apply] at h
    exact hZ_dotProduct_xcolLow r c 0 (Or.inl h)
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem zrow_dotProduct_xcolLow {R C D : ℕ} (hR : 0 < R) (hD : 0 < D) (hC : 0 < C) :
    zrow R C 0 ⬝ᵥ xcolLow R C D 0 = 1 := by
  have h : ∀ q : RQ R C, zrow R C 0 q * xcolLow R C D 0 q =
      if q = ((⟨0, hR⟩ : Fin R), (⟨0, hC⟩ : Fin C)) then 1 else 0 := by
    rintro ⟨x, y⟩
    simp only [zrow, xcolLow, Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> simp_all
  simp only [dotProduct, h, sum_ite_eq', mem_univ, ite_true]

/-- The first column of the first patch: a logical `X` of weight `d`. -/
def patchCol (d k : ℕ) : Finset (RQ (chainR d k) d) :=
  univ.filter fun q => q.2.val = 0 ∧ q.1.val < d

theorem indicator_patchCol (d k : ℕ) :
    F2.indicator (patchCol d k) = xcolLow (chainR d k) d d 0 := by
  funext q
  simp [patchCol, xcolLow, F2.indicator_apply]

theorem card_patchCol (d k : ℕ) (hd : 1 ≤ d) : (patchCol d k).card = d := by
  have hle : d ≤ chainR d k := by simp only [chainR]; omega
  have e : patchCol d k = ((univ : Finset (Fin d)).map ⟨fun x => (⟨x.val, by omega⟩ :
      Fin (chainR d k)), fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩) ×ˢ
      {(⟨0, hd⟩ : Fin d)} := by
    ext ⟨x, y⟩
    simp only [patchCol, mem_filter, mem_univ, true_and, mem_product, mem_map,
      mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨x.val, h2⟩, rfl⟩, h1⟩
    · rintro ⟨⟨a, ha⟩, h1⟩
      exact ⟨h1, by rw [← ha]; exact a.isLt⟩
  rw [e, card_product, card_map, card_univ, Fintype.card_fin, card_singleton, mul_one]

/-- A `Z`-check off the first seam row meets the first column of the first patch evenly, in every
round. -/
theorem hZ_dot_xcolLow_of_row_ne (t : Fin (T + 1)) {b : Fin (rectSched (chainR d k) d).nZ}
    (h : (coordR b).1.val ≠ d) :
    (chainSched d k T m0 m1).hZ t b ⬝ᵥ xcolLow (chainR d k) d d 0 = 0 := by
  rw [cut_hZ]
  split_ifs
  · exact zero_dotProduct _
  · obtain ⟨⟨r', c⟩, rfl⟩ := finProdFinEquiv.surjective b
    rw [coordR_apply] at h
    exact hZ_dotProduct_xcolLow r' c 0 (Or.inl h)

/-- **After the merge window of the first seam**, and in every round if there is no seam, every
`Z`-check meets the first column of the first patch evenly. -/
theorem hZ_dot_xcolLow_after {t : Fin (T + 1)} (ht : k = 0 ∨ m1 1 < t.val)
    (b : Fin (rectSched (chainR d k) d).nZ) :
    (chainSched d k T m0 m1).hZ t b ⬝ᵥ xcolLow (chainR d k) d d 0 = 0 := by
  by_cases h : (coordR b).1.val = d
  · rw [cut_hZ]
    split_ifs with hz
    · exact zero_dotProduct _
    rcases ht with rfl | ht
    · obtain ⟨⟨r', c⟩, rfl⟩ := finProdFinEquiv.surjective b
      exact hZ_dotProduct_xcolLow r' c 0 (Or.inr (by simp [chainR]))
    · refine absurd ?_ hz
      have e : (d + 1) / (d + 1) = 1 := Nat.div_self (by omega)
      have hc : chainOff d m0 m1 t.val d = true := by
        simp only [chainOff, seamOff, Nat.mod_self, decide_true, e, Bool.true_and,
          Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_le]
        exact fun _ => ht
      simp only [zOff, h, hc, Bool.or_true]
  · exact hZ_dot_xcolLow_of_row_ne t h

/-- The observable overlaps of the first column of the first patch after the first merge
window. -/
noncomputable def colOverlap (d k : ℕ) : Fin k ⊕ Fin (k + 1) → F2 :=
  Sum.elim (fun _ => 0) fun j => zrow (chainR d k) d (j.val * (d + 1)) ⬝ᵥ xcolLow (chainR d k) d d 0

theorem colOverlap_ne_zero (hd : 1 ≤ d) : colOverlap d k ≠ 0 := by
  intro h
  have h0 := congrFun h (.inr 0)
  simp only [colOverlap, Sum.elim_inr, Fin.val_zero, zero_mul, Pi.zero_apply] at h0
  rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)] at h0
  exact one_ne_zero h0

theorem dReg_chainW_dot_after (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) {r : Fin (T + 1)}
    (hr : k = 0 ∨ m1 1 < r.val) (o : Fin k ⊕ Fin (k + 1)) :
    dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) r.val ⬝ᵥ
      xcolLow (chainR d k) d d 0 = colOverlap d k o := by
  rcases o with j | j
  · replace hr := hr.resolve_left (by have := j.isLt; omega)
    simp only [chainW, colOverlap, Sum.elim_inl, dReg_rMask]
    split_ifs with h
    · have hw := hM 1 le_rfl (by have := j.isLt; omega)
      have hj : j.val ≠ 0 := by
        intro hj0
        have h1 : j.val + 1 = 1 := by omega
        rw [h1] at h
        have := min_le_left (m0 1) T
        omega
      rw [zU, sum_dotProduct]
      refine Finset.sum_eq_zero fun b hb => hZ_dot_xcolLow_of_row_ne _ ?_
      rw [seamBand, band, mem_filter] at hb
      have h2 : 2 * (d + 1) ≤ (j.val + 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 := hb.2.1
      unfold sRow at h3
      omega
    · exact zero_dotProduct _
  · simp only [chainW, colOverlap, Sum.elim_inr, dReg_obsRow]

theorem card_rounds_after {a : ℕ} (ha : a ≤ T) :
    (univ.filter fun r : Fin (T + 1) => a < r.val).card = T - a := by
  have e : (univ.filter fun r : Fin (T + 1) => a < r.val) = Finset.Ioi ⟨a, by omega⟩ := by
    ext r
    simp [Fin.lt_def]
  rw [e, Fin.card_Ioi]
  simp

/-- The observables flipped by idle faults on the first column of the first patch in round `r`. -/
theorem L_patchCol (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) (r : Fin (T + 1)) :
    (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).L *ᵥ
      F2.indicator (faultSetAt (chainSched d k T m0 m1) r ∅ (patchCol d k)) = fun o =>
        dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) r.val ⬝ᵥ
          xcolLow (chainR d k) d d 0 := by
  rw [L_faultSetAt _ _ fun o => (chainW_detCond_bot hd hM o).1, hookVec_empty, zero_add,
    indicator_patchCol]

/-- In round `0` these faults flip the logical `Z` of the first patch. -/
theorem L_patchCol_zero_ne (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) :
    (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).L *ᵥ
      F2.indicator (faultSetAt (chainSched d k T m0 m1) 0 ∅ (patchCol d k)) ≠ 0 := fun h => by
  have h0 := congrFun ((L_patchCol hd hM 0).symm.trans h) (.inr 0)
  rw [Fin.val_zero, dReg_chainW_zero hd hM] at h0
  simp only [chainLog, Fin.val_zero, zero_mul, Pi.zero_apply] at h0
  rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)] at h0
  exact one_ne_zero h0

/-- **The spacelike logical at the start**: idle faults on the first column of the first patch in
round `0` trigger no detector. -/
theorem H_patchCol_zero {W : Fin k ⊕ Fin (k + 1) →
    Fin (circT (chainSched d k T m0 m1)).numMeas → F2} :
    (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) W).H *ᵥ
      F2.indicator (faultSetAt (chainSched d k T m0 m1) 0 ∅ (patchCol d k)) = 0 :=
  H_faultSetAt fun c hc => by
    rw [hookVec_empty, zero_add, indicator_patchCol]
    have h := (chainE_detCond c hc).2.1
    rw [LinearCode.dual_dual] at h
    exact LinearCode.mem_dual.1 (xcolLow_mem_dual_patchZ d k) _ h

/-- **The spacelike logicals after the merge window of the first seam**, and in every round if there
is no seam. -/
theorem H_patchCol_after {W : Fin k ⊕ Fin (k + 1) →
    Fin (circT (chainSched d k T m0 m1)).numMeas → F2}
    {r : Fin (T + 1)} (hr : k = 0 ∨ m1 1 < r.val) :
    (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) W).H *ᵥ
      F2.indicator (faultSetAt (chainSched d k T m0 m1) r ∅ (patchCol d k)) = 0 :=
  H_faultSetAt fun c _ => by
    rw [hookVec_empty, zero_add, indicator_patchCol]
    exact dReg_detRow_dotProduct_of_ge (S := chainSched d k T m0 m1)
      (fun _ hr' b => hZ_dot_xcolLow_after (hr.imp_right fun h => h.trans_le hr') b) c

/-! ### The timelike logical -/

/-- The seam check of seam `j`: the `Z`-plaquette at row `j (d + 1)`, column `0`, between the
seam row `j (d + 1) - 1` and the first row of patch `j`. -/
def seamCheck (d k j : ℕ) (hj : j ≤ k) : Fin (rectSched (chainR d k) d).nZ :=
  finProdFinEquiv (⟨j * (d + 1), by change _ < k * (d + 1) + d + 1; nlinarith⟩, ⟨0, by omega⟩)

theorem coordR_seamCheck (j : ℕ) (hj : j ≤ k) :
    (coordR (seamCheck d k j hj)).1.val = j * (d + 1) := by
  simp [seamCheck]

/-- **The seam check is switched on exactly in its window.** -/
theorem zOff_seamCheck (hd : 1 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ k) (ρ : ℕ) :
    zOff (chainOff d m0 m1 ρ) (seamCheck d k j hj) = !decide (m0 j ≤ ρ ∧ ρ ≤ m1 j) := by
  have hrow := coordR_seamCheck (d := d) (k := k) j hj
  have h1 : 1 ≤ j * (d + 1) := by nlinarith
  have hs : seamOff d (j * (d + 1) - 1) = true := by
    simp only [seamOff, decide_eq_true_eq]
    rw [Nat.sub_add_cancel h1, Nat.mul_mod_left]
  have hn : seamOff d (j * (d + 1)) = false := by
    simp only [seamOff, decide_eq_false_iff_not]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod_of_dvd _ (dvd_refl _),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hidx : (j * (d + 1) - 1 + 1) / (d + 1) = j := by
    rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel _ (by omega)]
  simp only [zOff, hrow, chainOff, hs, hn, hidx, Bool.true_and, Bool.false_and, Bool.or_false]

theorem seamCheck_mem_seamBand (hd : 1 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ k) :
    seamCheck d k j hj ∈ seamBand d k j := by
  have hrow := coordR_seamCheck (d := d) (k := k) j hj
  have h1 : 2 ≤ j * (d + 1) := by nlinarith
  rw [seamBand, band, mem_filter, hrow]
  refine ⟨mem_univ _, ?_⟩
  simp only [sRow]
  omega

/-- **The timelike logical of seam `j`**: the readout errors of the seam check in all rounds of its
window trigger no detector, since neither end of the window is compared, and flip the outcome of
the seam. -/
theorem isLogical_roZSet_seamCheck (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) (j : Fin k)
    (hj0 : 1 ≤ m0 (j.val + 1)) (hj1 : m1 (j.val + 1) < T) :
    (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).IsLogical
      (F2.indicator (roZSet (chainSched d k T m0 m1) (seamCheck d k (j.val + 1) (by omega))
        (window T (m0 (j.val + 1)) (m1 (j.val + 1))))) := by
  have hwin := hM (j.val + 1) (by omega) (by omega)
  set b := seamCheck d k (j.val + 1) (by omega) with hbdef
  have hzo := zOff_seamCheck (k := k) (m0 := m0) (m1 := m1) hd (j := j.val + 1) (by omega)
    (by omega)
  have hE0 : ∀ t : Fin (T + 2), t.val = m0 (j.val + 1) → (t, b) ∈ chainE d k T m0 m1 := by
    intro t ht
    simp only [chainE, chgE, mem_filter, mem_univ, true_and]
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [hzo, hzo, ht, decide_eq_true (by omega : m0 (j.val + 1) ≤ m0 (j.val + 1) ∧
        m0 (j.val + 1) ≤ m1 (j.val + 1)),
      decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m0 (j.val + 1) - 1 ∧
        m0 (j.val + 1) - 1 ≤ m1 (j.val + 1)))]
    decide
  have hE1 : ∀ t : Fin (T + 2), t.val = m1 (j.val + 1) + 1 →
      (t, b) ∈ chainE d k T m0 m1 := by
    intro t ht
    simp only [chainE, chgE, mem_filter, mem_univ, true_and]
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [hzo, hzo, ht, Nat.add_sub_cancel,
      decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m1 (j.val + 1) + 1 ∧
        m1 (j.val + 1) + 1 ≤ m1 (j.val + 1))),
      decide_eq_true (by omega : m0 (j.val + 1) ≤ m1 (j.val + 1) ∧
        m1 (j.val + 1) ≤ m1 (j.val + 1))]
    decide
  have ho : ∑ r ∈ window T (m0 (j.val + 1)) (m1 (j.val + 1)),
      chainW d k T m0 m1 (.inl j) (mIdx (Sum.inl (r, b))) ≠ 0 := by
    have hbB : b ∈ seamBand d k (j.val + 1) :=
      seamCheck_mem_seamBand (k := k) hd (j := j.val + 1) (by omega) (by omega)
    rw [chainW_inl hM, sum_congr rfl fun r _ =>
      rMask_apply_inl (S := chainSched d k T m0 m1) _ _ r b]
    simp only [hbB, and_true]
    rw [sum_ite_eq']
    simp only [window, mem_filter, mem_univ, le_refl, hwin.1, and_self, ↓reduceIte]
    exact one_ne_zero
  exact isLogical_roZSet (S := chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)
    (fun o => (chainW_detCond_bot hd hM o).1) b hwin.1 hj1 hE0 hE1 ho

end TVChain
