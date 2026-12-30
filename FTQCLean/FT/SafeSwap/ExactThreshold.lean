/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.MalignantPairsOverlapping
import FTQCLean.FT.SafeSwap.ParallelBook
import FTQCLean.FT.Tower.CoherentExactFrag

/-!
# Exact-coefficient universal nearest-neighbour Hamiltonian threshold (`> 125×` sharper)

`FTQCLean.FT.SafeSwap.ParallelBook` proves Gottesman's Theorems 10.4 and 15.5 for universal
circuits over an arbitrary finite gate set on two lines or two rows of the 2D square lattice,
with nearest-neighbour gates and safe SWAPs at every level (`FProg.threshold_layers_safeSwap` and
`FProg.threshold_hamiltonian_layers_safeSwap`), at the threshold rate
`safeThreshold K = 1 / (2 safeC K)` where `safeC K = 29702496 · (2 safeM K 147 2754)²`
(`≈ 5.72 × 10⁻²⁹` on two offset lines, `≈ 3.22 × 10⁻²⁹` on two rows of the square lattice).

Using the exact-coefficient fragile-site representation
`DagExRec.Wiring.hasRepW_subset_badFrag_exact` (`FTQCLean.FT.Tower.CoherentExactFrag`,
`K = 1004 / 1000`, lowering the Steane exRec constant from `29702496` to `940000` and the injection
linear factor from `5472` to `25`) together with the sharp routed-rate expansion
`(1 + p) ^ M - 1 ≤ (1001 / 1000) M p` lowers `safeC K` to

`safeCExact K = 945000 · (safeM K 147 2754)²`

(`125 · safeThreshold K < safeThresholdExact K`, **`125.7×` sharper**), raising the proved
universal nearest-neighbour CP-fault and continuous-time Hamiltonian thresholds to:
* `safeThresholdExact 3 = 1 / 139004076456258494544000000 ≈ 7.194 × 10⁻²⁷` (Fig. 15.1a, two
  offset lines, `K = 3`),
* `safeThresholdExact 4 = 1 / 247071681399388312656000000 ≈ 4.047 × 10⁻²⁷` (Fig. 15.1b, two
  rows of the 2D square lattice, `K = 4`),

with the exact same `O(T log (2 + T / ε) ^ 61)` polylogarithmic overhead.

## Main definitions

* `HilbertMB.MemTower.safeCExact`, `safeNExact`, `safeJExact`: exact-coefficient safe-SWAP tower
  constants.
* `HilbertMB.MemTower.FProg.safeThresholdExact`: `1 / (2 safeCExact K)`.

## Main statements

* `HilbertMB.MemTower.QSpec.SharpClose.compile_exact`: exact-coefficient two-rate Steane
  compilation (`fragStep 940000 25 1`).
* `HilbertMB.MemTower.FProg.safeThresholdExact_gt_mul_safeThreshold`: formal `> 125×` improvement
  for every `K`.
* `HilbertMB.MemTower.FProg.safeThresholdExact_three`, `safeThresholdExact_four`: exact rational
  values on two offset lines and two rows of the square lattice.
* `HilbertMB.MemTower.FProg.threshold_layers_safeSwap_exact`,
  `HilbertMB.MemTower.FProg.threshold_hamiltonian_layers_safeSwap_exact`: **`> 125×` sharper
  universal nearest-neighbour CP-fault and continuous-time Hamiltonian threshold theorems**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 10.4, Sections 13.4, 15.2.2, 15.2.3; Section 15.8.3 (Definition 15.2, Lemma 15.7,
Theorem 15.5).
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit SteaneKit CSSTower MTower MInj DistillTower MagicRealize CDist
  MemEC QHam SafeSwap Geometry CRec

namespace MemTower

universe w

/-! ### Helper arithmetic and generalized two-rate iteration -/

/-- Sharp upper bound `(1 + p) ^ M - 1 ≤ (M * p) / (1 - M * p)` for `0 ≤ p ≤ 1`, `M * p < 1`. -/
private theorem one_add_pow_sub_one_le_div {p : ℝ} (M : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hMp : (M : ℝ) * p < 1) :
    (1 + p) ^ M - 1 ≤ ((M : ℝ) * p) / (1 - (M : ℝ) * p) := by
  have h1 : (1 + p) ^ M * (1 - p) ^ M ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - (M : ℝ) * p ≤ (1 - p) ^ M := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) M
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have hpos : 0 < 1 - (M : ℝ) * p := by linarith
  have hle : (1 + p) ^ M ≤ 1 / (1 - (M : ℝ) * p) := by
    rw [le_div_iff₀ hpos]
    calc (1 + p) ^ M * (1 - (M : ℝ) * p) ≤ (1 + p) ^ M * (1 - p) ^ M :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := h1
  have hsub : 1 / (1 - (M : ℝ) * p) - 1 = ((M : ℝ) * p) / (1 - (M : ℝ) * p) := by
    field_simp [hpos.ne']
    ring
  linarith

/-- Two-rate iteration with arbitrary injection smallness multiplier `B ≥ 0`. -/
theorem of_iterate_fragStep_of_mul {B C N : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hN : 0 ≤ N)
    {P : ℕ → (Bool → ℝ) → Prop}
    (hP : ∀ k {r : Bool → ℝ}, 0 ≤ r → C * r false ≤ 1 / 2 →
      B * (r true + 2 * (N + 1) * r false) ≤ 1 → P k (fragStep C N 1 r) → P (k + 1) r) :
    ∀ (k : ℕ) {r : Bool → ℝ}, 0 ≤ r → C * r false ≤ 1 / 2 →
      B * (r true + 2 * (N + 1) * r false) ≤ 1 → P 0 ((fragStep C N 1)^[k] r) → P k r
  | 0, _, _, _, _, h => h
  | k + 1, r, hr, hc, hω, h => by
    have hc0 : 0 ≤ r false := hr false
    have hNc : 0 ≤ N * r false := mul_nonneg hN hc0
    have h1 : C * r false ^ 2 ≤ r false / 2 := by nlinarith
    have h2 : 0 ≤ C * r false ^ 2 := by positivity
    refine hP k hr hc hω
      (of_iterate_fragStep_of_mul hB hC hN hP k (mapsTo_fragStep hC.le hN 1 hr) ?_ ?_ ?_)
    · simp only [fragStep]
      nlinarith
    · simp only [fragStep]
      rw [show 1 + 1 = 2 from rfl]
      have hsub : r true + N * r false + C * r false ^ 2 + 2 * (N + 1) * (C * r false ^ 2) ≤
          r true + 2 * (N + 1) * r false := by nlinarith
      exact (mul_le_mul_of_nonneg_left hsub hB).trans hω
    · rwa [← Function.iterate_succ_apply]

/-! ### Exact-coefficient two-rate Steane compilation (`940000`, `25`) -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]
  {S : QSpec Q n Out} {ν : Out → ℝ} {e : ℝ}

/-- Exact-coefficient pair/smallness arithmetic for `m ≤ 1363` and `1500000 * c ≤ 1`. -/
private theorem exact_pair_rates {c : ℝ} (hc0 : 0 ≤ c) (hc : 1500000 * c ≤ 1) :
    (∀ m ≤ 1363, (1 + 2 * (1004 / 1000) * c) ^ m ≤ 1002 / 1000) ∧
      (∀ m ≤ 1363, (1 + (1004 / 1000) * c) ^ m ≤ 1001 / 1000) ∧
      (∀ m ≤ 1363, (1 + (1004 / 1000) * c) ^ m - 1 ≤ 1370 * c) := by
  have hbase2 : (1 : ℝ) ≤ 1 + 2 * (1004 / 1000) * c := by linarith only [hc0]
  have hbase1 : (1 : ℝ) ≤ 1 + (1004 / 1000) * c := by linarith only [hc0]
  have hcond1 : (1002 / 1000 : ℝ) * (1363 : ℕ) * (2 * (1004 / 1000) * c) ≤ 1002 / 1000 - 1 := by
    push_cast
    linarith only [hc0, hc]
  have hcond2 : (1001 / 1000 : ℝ) * (1363 : ℕ) * ((1004 / 1000) * c) ≤ 1001 / 1000 - 1 := by
    push_cast
    linarith only [hc0, hc]
  have hlin : ((1363 : ℕ) : ℝ) * ((1004 / 1000) * c) /
      (1 - ((1363 : ℕ) : ℝ) * ((1004 / 1000) * c)) ≤ 1370 * c := by
    rw [div_le_iff₀ (by push_cast; linarith only [hc0, hc])]
    push_cast
    nlinarith only [hc0, hc]
  have h3 : (1 + (1004 / 1000) * c) ^ 1363 - 1 ≤ 1370 * c :=
    (one_add_pow_sub_one_le_div 1363 (p := (1004 / 1000) * c)
      (by positivity) (by linarith only [hc0, hc]) (by push_cast; linarith only [hc0, hc])).trans
      hlin
  have h1 : (1 + 2 * (1004 / 1000) * c) ^ 1363 ≤ 1002 / 1000 :=
    AGPLemma10.one_add_mul_pow_le 1363 (by norm_num) (by positivity) hcond1
  have h2 : (1 + (1004 / 1000) * c) ^ 1363 ≤ 1001 / 1000 :=
    AGPLemma10.one_add_mul_pow_le 1363 (by norm_num) (by positivity) hcond2
  exact ⟨fun m hm => (pow_le_pow_right₀ hbase2 hm).trans h1,
    fun m hm => (pow_le_pow_right₀ hbase1 hm).trans h2,
    fun m hm => (sub_le_sub_right (pow_le_pow_right₀ hbase1 hm) 1).trans h3⟩

omit [DecidableEq Out] in
/-- **Exact-coefficient compilation rates** (`K = 1004 / 1000`):
ordinary locations reduce to `940000 · r false ^ 2`, and injections to
`r true + 25 · r false + 940000 · r false ^ 2`. -/
theorem compile_rates_exact {r : Bool → ℝ} (hr : 0 ≤ r) (hc : 1500000 * r false ≤ 1)
    (hω : 2000 * r true ≤ 1) (j : Fin (n + 2)) :
    ∏ s ∈ S.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j fun _ => false,
        (1 + 2 * (1004 / 1000) * S.siteRate r s) ≤ 1004 / 1000 ∧
      S.layout.W.fragRateExact S.fragSites (S.siteRate r) (1004 / 1000) j ≤
        fragStep 940000 25 1 r (S.injKind j) := by
  classical
  have hc0 : (0 : ℝ) ≤ r false := hr false
  have hω0 : (0 : ℝ) ≤ r true := hr true
  have hs0 := siteRate_nonneg (S := S) hr
  have hK0 : (0 : ℝ) ≤ 1004 / 1000 := by norm_num
  have hKs0 : ∀ s, 0 ≤ (1004 / 1000 : ℝ) * S.siteRate r s := fun s => mul_nonneg hK0 (hs0 s)
  have h2Ks0 : ∀ s, 0 ≤ 2 * (1004 / 1000 : ℝ) * S.siteRate r s := fun s =>
    mul_nonneg (by norm_num) (hs0 s)
  set E := S.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j fun _ => false with hE
  have hcard : #E ≤ 1363 := S.card_exRec_le j _
  obtain ⟨hpow2, hpow1, hsub1⟩ := exact_pair_rates hc0 hc
  have hch_le : ∀ m ≤ 1363, ((m.choose 2 : ℕ) : ℝ) ≤ 928203 := fun m hm => by
    exact_mod_cast (Nat.choose_le_choose 2 hm).trans_eq (by rw [Nat.choose_two_right])
  unfold DagExRec.Wiring.fragRateExact
  rw [← hE]
  cases hk : S.injKind j with
  | false =>
    have hle : ∀ s ∈ E, S.siteRate r s ≤ r false := fun s hs =>
      (siteRate_le hr hs).resolve_right fun h => by simp [hk] at h
    have hfr : S.fragSites j = ∅ := by
      have : ¬ (S.kind j).IsInj := by simpa [injKind] using hk
      simp only [fragSites, this, ite_false]
    constructor
    · calc _ ≤ ∏ _s ∈ E, (1 + 2 * (1004 / 1000) * r false) :=
            prod_le_prod₀ (fun s _ => by linarith [h2Ks0 s]) fun s hs => by linarith [hle s hs]
        _ = (1 + 2 * (1004 / 1000) * r false) ^ #E := prod_const _
        _ ≤ 1002 / 1000 := hpow2 _ hcard
        _ ≤ 1004 / 1000 := by norm_num
    · rw [hfr, sum_empty, sum_empty, zero_add, zero_add]
      have hZ1 : ∑ Z ∈ E.powerset with 2 ≤ #Z, ∏ x ∈ Z, ((1004 / 1000 : ℝ) * S.siteRate r x) ≤
          928203 * ((1004 / 1000) * r false) ^ 2 * (1001 / 1000) :=
        (sum_two_le hKs0 (by positivity) fun s hs =>
          mul_le_mul_of_nonneg_left (hle s hs) hK0).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (hch_le _ hcard) (by positivity))
            (hpow1 _ hcard) (by positivity) (by positivity))
      have hP1 : ∏ x ∈ E, (1 + (1004 / 1000) * S.siteRate r x) ≤ 1001 / 1000 :=
        ((prod_le_prod₀ (fun s _ => by linarith [hKs0 s]) fun s hs => by linarith [hle s hs]).trans
          (le_of_eq (prod_const _))).trans (hpow1 _ hcard)
      refine (mul_le_mul hZ1 hP1 (prod_nonneg fun x _ => by linarith [hKs0 x])
        (by positivity)).trans ?_
      simp only [fragStep]
      rw [show (1 : ℕ) + 1 = 2 from rfl]
      nlinarith [sq_nonneg (r false)]
  | true =>
    set y : Site n (Layout.ULink S.blk) (Fin 226) (Fin 459) :=
      DagExRec.Site.gad (Lg := fun _ => Fin 459) j 1 with hy
    have hyE : y ∈ E := S.layout.W.mem_exRec.2 ((S.layout.W.inExRec_gad _ _ _ _).2 rfl)
    have hI : (S.kind j).IsInj := by simpa [injKind] using hk
    have hle : ∀ s ∈ E, s ≠ y → S.siteRate r s ≤ r false := fun s hs hsy =>
      (siteRate_le hr hs).resolve_right fun h => hsy h.2.1
    have hyr : S.siteRate r y ≤ r true := by
      rcases siteRate_le hr hyE with h | h
      · obtain ⟨x, hx⟩ := exists_siteE_of_mem_fragSites (S := S) (j := j) (a := 1) (by
          simp only [fragSites, hI, ite_true, mem_filter, mem_univ, true_and]
          exact (by norm_num : 1 < 21))
        have h1 := S.siteE_eq_gad hx
        have h2 : S.compile.injKind x = true := by
          simpa [injKind] using S.compile_isInj_of (h1.1 ▸ hI) h1.2
        rw [hy, ← hx, siteRate_siteE, h2]
      · exact h.2.2.le
    have hmE : #(E.erase y) ≤ 1363 := (card_le_card (erase_subset _ _)).trans hcard
    have hprod_ey : ∏ s ∈ E.erase y, (1 + (1004 / 1000) * S.siteRate r s) ≤ 1001 / 1000 := by
      calc _ ≤ ∏ _s ∈ E.erase y, (1 + (1004 / 1000) * r false) :=
            prod_le_prod₀ (fun s _ => by linarith [hKs0 s]) fun s hs => by
              linarith [hle s (mem_of_mem_erase hs) (ne_of_mem_erase hs)]
        _ = (1 + (1004 / 1000) * r false) ^ #(E.erase y) := prod_const _
        _ ≤ 1001 / 1000 := hpow1 _ hmE
    have hprod_E : ∏ s ∈ E, (1 + (1004 / 1000) * S.siteRate r s) ≤ 1002 / 1000 := by
      rw [← mul_prod_erase _ _ hyE]
      have h1 : 1 + (1004 / 1000 : ℝ) * S.siteRate r y ≤ 10006 / 10000 := by linarith
      calc _ ≤ (10006 / 10000 : ℝ) * (1001 / 1000) :=
            mul_le_mul h1 hprod_ey (prod_nonneg fun s _ => by linarith [hKs0 s]) (by norm_num)
        _ ≤ 1002 / 1000 := by norm_num
    constructor
    · rw [← mul_prod_erase _ _ hyE]
      have h1 : ∏ s ∈ E.erase y, (1 + 2 * (1004 / 1000) * S.siteRate r s) ≤ 1002 / 1000 := by
        calc _ ≤ ∏ _s ∈ E.erase y, (1 + 2 * (1004 / 1000) * r false) :=
              prod_le_prod₀ (fun s _ => by linarith [h2Ks0 s]) fun s hs => by
                linarith [hle s (mem_of_mem_erase hs) (ne_of_mem_erase hs)]
          _ = (1 + 2 * (1004 / 1000) * r false) ^ #(E.erase y) := prod_const _
          _ ≤ 1002 / 1000 := hpow2 _ hmE
      have h2 : 1 + 2 * (1004 / 1000 : ℝ) * S.siteRate r y ≤ 10011 / 10000 := by linarith
      calc _ ≤ (10011 / 10000 : ℝ) * (1002 / 1000) :=
            mul_le_mul h2 h1 (prod_nonneg fun s _ => by linarith [h2Ks0 s]) (by norm_num)
        _ ≤ 1004 / 1000 := by norm_num
    · have hb1 : (1 : Fin 459) ∈ S.fragSites j := by
        simp only [fragSites, hI, ite_true, mem_filter, mem_univ, true_and]
        exact (by norm_num : 1 < 21)
      have hcf : #((S.fragSites j).erase 1) ≤ 20 := by
        have h : #((S.fragSites j).erase 1) ≤ #((range 21).erase 1) :=
          card_le_card_of_injOn (fun b => b.val) (fun b hb => by
            obtain ⟨h1, h2⟩ := mem_erase.1 hb
            exact mem_erase.2 ⟨fun h => h1 (Fin.ext h), mem_range.2 (S.mem_fragSites h2).2⟩)
            fun b _ b' _ h => Fin.ext h
        simpa using h
      have hle_b : ∀ b ∈ (S.fragSites j).erase 1,
          S.siteRate r (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b) ≤ r false := fun b hb =>
        hle _ (S.layout.W.mem_exRec.2 ((S.layout.W.inExRec_gad _ _ _ _).2 rfl)) fun h =>
          (ne_of_mem_erase hb) (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective h)).2)
      -- Term 1: singleton fragile sites
      have ht1 : ∑ b ∈ S.fragSites j,
          S.siteRate r (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b) ≤
          r true + 20 * r false := by
        rw [← add_sum_erase _ _ hb1]
        refine add_le_add hyr ((sum_le_card_nsmul _ _ (r false) hle_b).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcf) hc0
      -- Term 2: singleton fragile sites extended by nonempty sets
      have ht2 : ∑ b ∈ S.fragSites j,
          (1004 / 1000 : ℝ) * S.siteRate r (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b) *
            (∏ x ∈ E.erase (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b),
              (1 + (1004 / 1000) * S.siteRate r x) - 1) ≤ 2 * r false := by
        rw [← add_sum_erase _ _ hb1]
        have h2a : (1004 / 1000 : ℝ) * S.siteRate r y *
            (∏ x ∈ E.erase y, (1 + (1004 / 1000) * S.siteRate r x) - 1) ≤ r false := by
          have hp_sub : ∏ x ∈ E.erase y, (1 + (1004 / 1000) * S.siteRate r x) - 1 ≤
              1370 * r false := by
            have hle_p : ∏ x ∈ E.erase y, (1 + (1004 / 1000) * S.siteRate r x) ≤
                (1 + (1004 / 1000) * r false) ^ #(E.erase y) := by
              calc _ ≤ ∏ _s ∈ E.erase y, (1 + (1004 / 1000) * r false) :=
                    prod_le_prod₀ (fun s _ => by linarith [hKs0 s]) fun s hs => by
                      linarith [hle s (mem_of_mem_erase hs) (ne_of_mem_erase hs)]
                _ = _ := prod_const _
            linarith [hsub1 _ hmE]
          have hsub0 : 0 ≤ ∏ x ∈ E.erase y, (1 + (1004 / 1000) * S.siteRate r x) - 1 :=
            sub_nonneg.2 (one_le_prod₀ fun x _ => by linarith [hKs0 x])
          calc _ ≤ ((1004 / 1000 : ℝ) * (1 / 2000)) * (1370 * r false) :=
                mul_le_mul (by linarith) hp_sub hsub0 (by norm_num)
            _ ≤ r false := by linarith
        have h2b : ∑ b ∈ (S.fragSites j).erase 1,
            (1004 / 1000 : ℝ) * S.siteRate r (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b) *
              (∏ x ∈ E.erase (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b),
                (1 + (1004 / 1000) * S.siteRate r x) - 1) ≤ r false := by
          have heach : ∀ b ∈ (S.fragSites j).erase 1,
              (1004 / 1000 : ℝ) * S.siteRate r (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b) *
                (∏ x ∈ E.erase (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b),
                  (1 + (1004 / 1000) * S.siteRate r x) - 1) ≤ (1 / 20) * r false := by
            intro b hb
            have hp_le : ∏ x ∈ E.erase (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b),
                (1 + (1004 / 1000) * S.siteRate r x) ≤ 1002 / 1000 :=
              (prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _)
                (fun x _ => by linarith [hKs0 x]) fun x _ _ => by linarith [hKs0 x]).trans hprod_E
            have hp0 : 0 ≤ ∏ x ∈ E.erase (DagExRec.Site.gad (Lg := fun _ => Fin 459) j b),
                (1 + (1004 / 1000) * S.siteRate r x) - 1 :=
              sub_nonneg.2 (one_le_prod₀ fun x _ => by linarith [hKs0 x])
            calc _ ≤ ((1004 / 1000 : ℝ) * r false) * (2 / 1000) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hle_b b hb) hK0) (by linarith) hp0
                    (by positivity)
              _ ≤ (1 / 20) * r false := by linarith
          refine (sum_le_card_nsmul _ _ _ heach).trans ?_
          rw [nsmul_eq_mul]
          have hcf' : (#((S.fragSites j).erase 1) : ℝ) ≤ 20 := by exact_mod_cast hcf
          nlinarith
        linarith
      -- Term 3: pairs and higher subsets
      have ht3 : (∑ Z ∈ E.powerset with 2 ≤ #Z,
          ∏ x ∈ Z, ((1004 / 1000 : ℝ) * S.siteRate r x)) *
          ∏ x ∈ E, (1 + (1004 / 1000) * S.siteRate r x) ≤
          3 * r false + 940000 * r false ^ 2 := by
        have h2 := sum_two_insert_le (notMem_erase y E) hKs0
          (q := (1004 / 1000) * r false) (w := (1004 / 1000) * r true) (by positivity)
          (fun s hs => mul_le_mul_of_nonneg_left
            (hle s (mem_of_mem_erase hs) (ne_of_mem_erase hs)) hK0)
          (mul_le_mul_of_nonneg_left hyr hK0)
        rw [insert_erase hyE] at h2
        have h3a : (#(E.erase y)).choose 2 * ((1004 / 1000) * r false) ^ 2 *
            (1 + (1004 / 1000) * r false) ^ #(E.erase y) ≤
            928203 * ((1004 / 1000) * r false) ^ 2 * (1001 / 1000) := by
          refine mul_le_mul ?_ (hpow1 _ hmE) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (hch_le _ hmE) (by positivity)
        have h3b : (1004 / 1000 : ℝ) * r true *
            (#(E.erase y) * ((1004 / 1000) * r false) *
              (1 + (1004 / 1000) * r false) ^ #(E.erase y)) ≤ 2 * r false := by
          have hmR : (#(E.erase y) : ℝ) ≤ 1363 := by exact_mod_cast hmE
          have hinner : (#(E.erase y) : ℝ) * ((1004 / 1000) * r false) *
              (1 + (1004 / 1000) * r false) ^ #(E.erase y) ≤
              1363 * ((1004 / 1000) * r false) * (1001 / 1000) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmR (by positivity)) (hpow1 _ hmE)
              (by positivity) (by positivity)
          calc _ ≤ ((1004 / 1000 : ℝ) * (1 / 2000)) *
                (1363 * ((1004 / 1000) * r false) * (1001 / 1000)) :=
                mul_le_mul (by linarith) hinner (by positivity) (by norm_num)
            _ ≤ 2 * r false := by linarith
        have hsum_le : ∑ Z ∈ E.powerset with 2 ≤ #Z,
            ∏ x ∈ Z, ((1004 / 1000 : ℝ) * S.siteRate r x) ≤
            928203 * ((1004 / 1000) * r false) ^ 2 * (1001 / 1000) + 2 * r false :=
          h2.trans (add_le_add h3a h3b)
        have hmul := mul_le_mul hsum_le hprod_E
          (prod_nonneg fun x _ => by linarith [hKs0 x]) (by positivity)
        refine hmul.trans ?_
        nlinarith [sq_nonneg (r false)]
      simp only [fragStep]
      rw [show (1 : ℕ) + 1 = 2 from rfl]
      linarith

/-- **Exact-coefficient two-rate compilation step** (Lemma 15.7 with fragile locations,
`C = 940000`, `N = 25`). -/
theorem SharpClose.compile_exact [Nonempty Q] {r : Bool → ℝ} (hr : 0 ≤ r)
    (hc : 1500000 * r false ≤ 1) (hω : 2000 * r true ≤ 1)
    (h : SharpClose.{w} S (fun j => fragStep 940000 25 1 r (S.injKind j)) ν e) :
    SharpClose.{w} S.compile (fun y => r (S.compile.injKind y)) ν e := by
  classical
  refine h.step S.badSetF (fun 𝒢 hg => hg.compile_fill) fun V _ _ W hW =>
    AmplitudeRep.isLocallyBounded_fibre S.badSetF (fun T => ?_) hW
  have h1 := (DagExRec.Wiring.hasRepW_subset_badFrag_exact (W := S.layout.W) (frag := S.fragSites)
    (siteRate_nonneg hr) (K := 1004 / 1000) (by norm_num)
    (fun j => (compile_rates_exact hr hc hω j).1) T).map S.siteE (siteRate_nonneg hr)
  simp only [siteRate_siteE] at h1
  exact h1.mono subset_rfl (prod_le_prod₀ (fun j _ => DagExRec.Wiring.fragRateExact_nonneg
    S.fragSites (siteRate_nonneg hr) (by norm_num) j) fun j _ =>
      (compile_rates_exact hr hc hω j).2)

end QSpec

/-! ### Exact-coefficient safe-SWAP tower constants (`> 125×` sharper) -/

/-- **Exact-coefficient level-reduction constant with safe SWAPs**:
`945000 · (safeM K 147 2754)²` (`> 125×` smaller than `safeC K = 29702496 · (2 safeM K 147 2754)²`).
-/
noncomputable def safeCExact (K : ℕ) : ℝ := 945000 * (safeM K 147 2754 : ℝ) ^ 2

/-- Exact-coefficient injection linear constant: `28 · safeM K 147 2754`. -/
noncomputable def safeNExact (K : ℕ) : ℝ := 28 * (safeM K 147 2754 : ℝ)

/-- Exact-coefficient injection factor down the tower: `2 (safeNExact K + 1) + 1`. -/
noncomputable def safeJExact (K : ℕ) : ℝ := 2 * (safeNExact K + 1) + 1

theorem safeCExact_pos (K : ℕ) : 0 < safeCExact K := by
  have := one_le_safeM K
  unfold safeCExact
  positivity

theorem safeNExact_nonneg (K : ℕ) : 0 ≤ safeNExact K := by
  have := one_le_safeM K
  unfold safeNExact
  positivity

theorem one_le_safeJExact (K : ℕ) : 1 ≤ safeJExact K := by
  have := safeNExact_nonneg K
  unfold safeJExact
  linarith

theorem safeCExact_bounds (K : ℕ) :
    10 ^ 8 * safeJExact K ≤ safeCExact K ∧ 10 ^ 18 * ((K : ℝ) + 1) ≤ safeCExact K := by
  have hM : (3000000 : ℝ) * (K + 1) ≤ safeM K 147 2754 := by
    have h : 3000000 * (K + 1) ≤ safeM K 147 2754 := by
      unfold safeM safeLen
      omega
    exact_mod_cast h
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  unfold safeJExact safeNExact safeCExact
  constructor <;> nlinarith

section SafeTowerExact

variable {m : ℕ} {Out : Type} [DecidableEq Out] {Adj : ℕ × Bool → ℕ × Bool → Prop}
  {r : SwapRule} {K N : ℕ} {ν : Out → ℝ} {e : ℝ}

/-- **Exact-coefficient one-level reduction with safe SWAPs**. -/
theorem QSpec.SharpClose.safeNext_exact [NeZero m]
    {T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out} (h : IsLines Adj T N)
    (hr : IsSwapRule Adj r K) {ρ : Bool → ℝ} (hρ : 0 ≤ ρ)
    (hc : safeCExact K * ρ false ≤ 1 / 2)
    (hω : 2000 * (ρ true + 2 * (safeNExact K + 1) * ρ false) ≤ 1)
    (hs : QSpec.SharpClose.{w} T.spec
      (fun j => fragStep (safeCExact K) (safeNExact K) 1 ρ (T.spec.injKind j)) ν e) :
    QSpec.SharpClose.{w} (T.safeNext hr N).spec
      (fun y => ρ ((T.safeNext hr N).spec.injKind y)) ν e := by
  have hM := one_le_safeM K
  have hc0 : 0 ≤ ρ false := hρ false
  have ht0 : 0 ≤ ρ true := hρ true
  have hsort := Tuple.monotone_sort T.safeTime
  have hrt := h.isRoutable hr
  unfold safeCExact safeNExact at hs
  unfold safeCExact at hc
  unfold safeNExact at hω
  set M := safeM K 147 2754
  set x := safeStep M ρ with hx
  have hx0 : 0 ≤ x := safeStep_nonneg M hρ
  have hMp : (M : ℝ) * ρ false ≤ 1 / 1890000 := by
    have h1 : (M : ℝ) * ρ false ≤ (M : ℝ) ^ 2 * ρ false :=
      mul_le_mul_of_nonneg_right (by nlinarith) hc0
    linarith
  have hp1 : ρ false ≤ 1 := by
    have h1 : ρ false ≤ (M : ℝ) * ρ false := le_mul_of_one_le_left hc0 hM
    linarith
  have hx0' : 0 ≤ x false := hx0 false
  have hx1 : x false ≤ (1001 / 1000) * (M : ℝ) * ρ false := by
    have hdiv := one_add_pow_sub_one_le_div M hc0 hp1 (by linarith)
    change (1 + ρ false) ^ M - 1 ≤ _
    refine hdiv.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hMp0 : 0 ≤ (M : ℝ) * ρ false := mul_nonneg M.cast_nonneg hc0
    nlinarith
  have hxt : x true = ρ true + (1 + ρ true) * x false := by
    simp only [hx, safeStep]
    ring
  have hx2 : x true ≤ ρ true + 2 * ((M : ℝ) * ρ false) := by
    rw [hxt]
    have htr : ρ true ≤ 1 / 2000 := by nlinarith
    nlinarith
  have hcx : 1500000 * x false ≤ 1 := by nlinarith
  have hωx : 2000 * x true ≤ 1 := by nlinarith
  refine QSpec.SharpClose.safeSwap (hrt.relist hsort) h.isDense.relist
    (fun j => h.safeTime_lt _) (h.2.1.compile.relist hrt.1 hsort) hρ
    (QSpec.SharpClose.relist hrt.1 hsort (ρ := fun y => x (T.spec.compile.injKind y))
      (fun y => hx0 _) (QSpec.SharpClose.compile_exact hx0 hcx hωx
        (hs.anti (fun j => ?_) fun j => ?_)))
  · exact mapsTo_fragStep (by norm_num) (by norm_num) 1 hx0 _
  · have h2 : x false ^ 2 ≤ (1001 / 1000) ^ 2 * (M : ℝ) ^ 2 * ρ false ^ 2 := by
      have hsq := pow_le_pow_left₀ hx0' hx1 2
      refine hsq.trans (le_of_eq ?_)
      ring
    norm_num at h2
    have hsq0 : 0 ≤ (M : ℝ) ^ 2 * ρ false ^ 2 := by positivity
    cases T.spec.injKind j with
    | false =>
      simp only [fragStep]
      rw [show (1 : ℕ) + 1 = 2 from rfl]
      nlinarith
    | true =>
      simp only [fragStep]
      rw [show (1 : ℕ) + 1 = 2 from rfl]
      nlinarith

/-- **Exact-coefficient multi-level tower reduction with safe SWAPs**. -/
theorem QSpec.SharpClose.safeTower_exact [NeZero m]
    {T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out} (h : IsLines Adj T N)
    (hr : IsSwapRule Adj r K) (l : ℕ) {ρ : Bool → ℝ} (hρ : 0 ≤ ρ)
    (hc : safeCExact K * ρ false ≤ 1 / 2)
    (hω : 2000 * (ρ true + 2 * (safeNExact K + 1) * ρ false) ≤ 1)
    (hs : QSpec.SharpClose.{w} T.spec
      (fun j => (fragStep (safeCExact K) (safeNExact K) 1)^[l] ρ (T.spec.injKind j)) ν e) :
    QSpec.SharpClose.{w} (T.safeTower hr N l).spec
      (fun y => ρ ((T.safeTower hr N l).spec.injKind y)) ν e :=
  of_iterate_fragStep_of_mul (by norm_num) (safeCExact_pos K) (safeNExact_nonneg K)
    (P := fun l ρ => QSpec.SharpClose.{w} (T.safeTower hr N l).spec
      (fun y => ρ ((T.safeTower hr N l).spec.injKind y)) ν e)
    (fun l {_} hρ hc hω hs => SharpClose.safeNext_exact (h.safeTower hr l) hr hρ hc hω hs)
    l hρ hc hω hs

/-- **Exact-coefficient bounds at level `l` over a routed circuit**. -/
theorem QSpec.SharpClose.safeRouted_exact {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {n : ℕ} {A : QSpec D n Out} {σ : Fin (n + 2) → ℕ} {col : D ≃ Fin m} {H : ℕ} [NeZero m]
    (h : A.IsRoutable σ col H) (hσ : Monotone σ) (hN : ∀ j, σ j < N) (hA : A.ResetFirst)
    (hr : IsSwapRule Adj r K) {p : ℝ} (hp : 0 ≤ p) (hc : safeCExact K * p ≤ 1 / 2)
    (hJ : 2000 * (safeJExact K * p) ≤ 1) (l : ℕ)
    (hs : QSpec.SharpClose.{w} A (fun j => safeStep (safeM K H N)
      (fun b => if b then safeJExact K * p else 1 / safeCExact K * (safeCExact K * p) ^ 2 ^ l)
        (A.injKind j)) ν e) :
    QSpec.SharpClose.{w} (A.safeRouted hσ hr col H N l).spec (fun _ => p) ν e := by
  have hC := safeCExact_pos K
  have hN' := safeNExact_nonneg K
  have hp' : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp
  have hJ' : 2000 * (p + 2 * (safeNExact K + 1) * p) ≤ 1 := by
    unfold safeJExact at hJ
    linarith
  have hit := (mapsTo_fragStep (N := safeNExact K) hC.le hN' 1).iterate l hp'
  refine SharpClose.safeTower_exact (ρ := fun _ => p) (h.isLines hσ hr N) hr l hp' hc hJ'
    (SharpClose.safeSwap (G := N) h (fun _ _ _ _ h1 h2 => absurd h1 (by omega)) hN hA hit
      (hs.anti (fun j => safeStep_nonneg _ hit _) fun j => ?_))
  set z := (fragStep (safeCExact K) (safeNExact K) 1)^[l] fun _ => p
  have h0 : z false = 1 / safeCExact K * (safeCExact K * p) ^ 2 ^ l :=
    iterate_fragStep_false hC.ne' _ _
  have h1 : z true ≤ safeJExact K * p :=
    (iterate_fragStep_true_le hC hN' hp' hc l).trans (le_of_eq (by unfold safeJExact; ring))
  have h2 : 0 ≤ z false := hit false
  cases A.injKind j with
  | false =>
    simp only [safeStep, Bool.false_eq_true, ite_false]
    rw [h0]
  | true =>
    simp only [safeStep, Bool.false_eq_true, ite_false, ite_true]
    rw [← h0]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _

end SafeTowerExact

/-! ### Exact-coefficient universal nearest-neighbour thresholds (`> 125×` sharper) -/

namespace FProg

/-- **Exact-coefficient safe-SWAP threshold rate**: `1 / (2 safeCExact K)`. -/
noncomputable def safeThresholdExact (K : ℕ) : ℝ := 1 / (2 * safeCExact K)

theorem safeThresholdExact_pos (K : ℕ) : 0 < safeThresholdExact K := by
  have := safeCExact_pos K
  unfold safeThresholdExact
  positivity

theorem safeCExact_mul_safeThresholdExact (K : ℕ) :
    safeCExact K * safeThresholdExact K = 1 / 2 := by
  have := (safeCExact_pos K).ne'
  unfold safeThresholdExact
  field_simp

theorem safeJExact_mul_safeThresholdExact_le (K : ℕ) :
    10 ^ 8 * (safeJExact K * safeThresholdExact K) ≤ 1 / 2 := by
  rw [← safeCExact_mul_safeThresholdExact K, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (safeCExact_bounds K).1 (safeThresholdExact_pos K).le

/-- Formal `> 125×` improvement over `safeThreshold K` for every exchange length `K`. -/
theorem safeThresholdExact_gt_mul_safeThreshold (K : ℕ) :
    125 * safeThreshold K < safeThresholdExact K := by
  have hM1 : (0 : ℝ) < safeM K 147 2754 := lt_of_lt_of_le zero_lt_one (one_le_safeM K)
  have hM : (0 : ℝ) < (safeM K 147 2754 : ℝ) ^ 2 := by positivity
  unfold safeThresholdExact safeThreshold safeCExact safeC
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Exact-coefficient threshold on two offset lines (`K = 3`, Fig. 15.1a)**:
`1 / 139004076456258494544000000 ≈ 7.194 × 10⁻²⁷` (`125.7×` above `safeThreshold 3 ≈ 5.72 × 10⁻²⁹`).
-/
theorem safeThresholdExact_three :
    safeThresholdExact 3 = 1 / 139004076456258494544000000 := by
  norm_num [safeThresholdExact, safeCExact, safeM, safeLen]

/-- **Exact-coefficient threshold on two rows of the 2D square lattice (`K = 4`, Fig. 15.1b)**:
`1 / 247071681399388312656000000 ≈ 4.047 × 10⁻²⁷` (`125.7×` above `safeThreshold 4 ≈ 3.22 × 10⁻²⁹`).
-/
theorem safeThresholdExact_four :
    safeThresholdExact 4 = 1 / 247071681399388312656000000 := by
  norm_num [safeThresholdExact, safeCExact, safeM, safeLen]

/-- Exact-coefficient charged-fault step at `safeThresholdExact K`. -/
theorem sharpClose_safeStep_exact {K : ℕ} {Q Out : Type} [Fintype Q] [DecidableEq Q]
    [DecidableEq Out] {n : ℕ} {A : QSpec Q n Out} {ν : Out → ℝ} {r k M : ℕ}
    (hA : ∀ {a ω : ℝ}, 0 ≤ a → 0 ≤ ω → QSpec.SharpClose.{w} A
      (fun j => if A.injKind j = true then ω else a) ν
        ((1 + a) ^ (n + 2) * (1 + malCost r ω) ^ k - 1))
    {ε y : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hy0 : 0 ≤ y)
    (h : ((M * (n + 2) : ℕ) : ℝ) * y + k * malCost r (2 * safeJExact K * safeThresholdExact K) ≤
      ε / (20 * safeCExact K)) :
    QSpec.SharpClose.{w} A (fun j => safeStep M
      (fun b => if b then safeJExact K * safeThresholdExact K else y) (A.injKind j)) ν ε := by
  have hC := safeCExact_pos K
  have hp0 := safeThresholdExact_pos K
  have hJp := safeJExact_mul_safeThresholdExact_le K
  have hJp0 : safeThresholdExact K ≤ safeJExact K * safeThresholdExact K :=
    le_mul_of_one_le_left hp0.le (one_le_safeJExact K)
  have hp : safeThresholdExact K / 10 = 1 / (20 * safeCExact K) := by
    rw [safeThresholdExact]
    field_simp
    norm_num
  set p := safeThresholdExact K
  have hC1 : 1 ≤ 20 * safeCExact K := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    linarith [(safeCExact_bounds K).2]
  set ε₁ := ε / (20 * safeCExact K) with hε₁'
  have hε₁ε : ε₁ ≤ ε / 20 := by
    have : 1 ≤ safeCExact K := by
      have hK : (0 : ℝ) ≤ K := K.cast_nonneg
      linarith [(safeCExact_bounds K).2]
    rw [hε₁', div_le_div_iff_of_pos_left hε (by positivity) (by norm_num)]
    linarith
  have hε₁p : ε₁ ≤ p / 10 := by
    rw [hp, hε₁']
    gcongr
  have hJ1 := one_le_safeJExact K
  have hω0 : 0 ≤ 2 * safeJExact K * p := by positivity
  have hY0 := malCost_nonneg r hω0
  have hk0 : 0 ≤ k * malCost r (2 * safeJExact K * p) := by positivity
  have hDy1 : M * y ≤ ε₁ := by
    refine (mul_le_mul_of_nonneg_right ?_ hy0).trans (by linarith :
      ((M * (n + 2) : ℕ) : ℝ) * y ≤ ε₁)
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hc1 : (1 + y) ^ M - 1 ≤ 2 * M * y := QHam.one_add_pow_sub_one_le M hy0 (by linarith)
  have hc0 : 0 ≤ (1 + y) ^ M - 1 := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hy0))
  have hsharp := hA hc0 hω0
  rw [add_sub_cancel, ← pow_mul] at hsharp
  refine (hsharp.anti (fun j => safeStep_nonneg _ ?_ _) fun j => ?_).mono_right ?_
  · rintro (_ | _)
    · exact hy0
    · exact hp0.le.trans hJp0
  · cases A.injKind j with
    | false => exact le_rfl
    | true =>
      simp only [safeStep, Bool.false_eq_true, ite_false, ite_true]
      have h4 : safeJExact K * p * ((1 + y) ^ M - 1) ≤ (1 + y) ^ M - 1 :=
        mul_le_of_le_one_left hc0 (by linarith)
      have h5 : (1 + safeJExact K * p) * (1 + y) ^ M - 1 =
          safeJExact K * p + ((1 + y) ^ M - 1) + safeJExact K * p * ((1 + y) ^ M - 1) := by ring
      rw [h5]
      linarith
  · exact (one_add_pow_mul_sub_one_le hy0 hY0 h (by linarith)).trans (by linarith)

variable {Adj : ℕ × Bool → ℕ × Bool → Prop} {s : SwapRule} {K : ℕ}

/-- Exact-coefficient choice of rounds and level for words local on a line. -/
theorem exists_sharpClose_lineWord_exact (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : ι → ℕ} {h D : ℕ}
      {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hg : LineWord c h D gl σ) {ε : ℝ}, 0 < ε →
        ∃ r l : ℕ, (ε < 1 → QSpec.SharpClose.{w} (hg.ft hs r l).spec
            (fun _ => safeThresholdExact K) (wordLaw gl) ε) ∧
          (((hg.ft hs r l).n + 2 : ℕ) : ℝ) ≤
            polyBound C 57 ((h + 1) * (Fintype.card ι * (D + 1))) ε := by
  have hC := safeCExact_pos K
  obtain ⟨hb1, hb2⟩ := safeCExact_bounds K
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hJ1 := one_le_safeJExact K
  have hC1 : 1 ≤ 20 * safeCExact K := by linarith
  have hF1 : (1 : ℝ) ≤ safeF K := Nat.one_le_cast.2 (Nat.mul_pos (Nat.succ_pos _) (by norm_num))
  have hB : (1 : ℝ) ≤ lineC K := Nat.one_le_cast.2 (Nat.mul_pos (by norm_num) (Nat.succ_pos _))
  obtain ⟨C₁, hC₁, h₁⟩ := exists_rl_powBound (C := safeCExact K) (J := 2 * (2 * safeJExact K))
    (B := lineC K) (F := safeF K) (a := 29) (e := 7) (by linarith) (by linarith) hB hF1
    (by linarith) (by exact_mod_cast ha)
  obtain ⟨C, hC0, h₂⟩ := exists_polyBound_div hC₁ hC1 57
  refine ⟨C, hC0, fun {ι} _ _ _ {c h D gl σ} hg {ε} hε => ?_⟩
  have hp0 := safeThresholdExact_pos K
  have hCp := safeCExact_mul_safeThresholdExact K
  have hJp := safeJExact_mul_safeThresholdExact_le K
  have hε₁ : 0 < ε / (20 * safeCExact K) := by positivity
  have hV : gl.length + 1 ≤ (h + 1) * (Fintype.card ι * (D + 1)) := by
    have h3 := hg.length_le
    have h4 := Fintype.card_pos (α := ι)
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    rw [mul_add, mul_one]
    omega
  obtain ⟨r, l, herr, hsize⟩ := h₁ hp0.le hCp.le gl.length _ hV hε₁
  obtain ⟨hB1, hB2⟩ := hg.base_le K r
  refine ⟨r, l, fun h1 => ?_, ?_⟩
  · set p := safeThresholdExact K
    have hy0 : 0 ≤ 1 / safeCExact K * (safeCExact K * p) ^ 2 ^ l := by positivity
    have hω0 : 0 ≤ 2 * safeJExact K * p := by positivity
    have hmal : gl.length * malCost r (2 * safeJExact K * p) ≤ _ :=
      mul_malCost_le r gl.length hω0 (by linarith)
    have herr' := herr ((div_le_self hε.le hC1).trans_lt h1)
    have hsqrt := Real.sqrt_nonneg (gl.length *
      (105 ^ (2 ^ r - 1) * (2 * (2 * safeJExact K) * p) ^ 2 ^ r))
    have hDy := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hB1) hy0
    push_cast at hDy herr'
    have hsum : ((safeM K (cellW 1 r * (h + 1)) (lineDepth D r) * (lenG gl r + 2) : ℕ) : ℝ) *
        (1 / safeCExact K * (safeCExact K * p) ^ 2 ^ l) +
        gl.length * malCost r (2 * safeJExact K * p) ≤ ε / (20 * safeCExact K) := by
      push_cast
      linarith
    exact QSpec.SharpClose.safeRouted_exact (hg.isRoutable_prog r) _ (fun j => QSpec.stretch_lt
      (QSpec.wireSlot_lt _ _ _) (gTime_lt hg.lt r) _) (hg.resetFirst_prog r) hs hp0.le hCp.le
      (by linarith) l (sharpClose_safeStep_exact (hg.sharpClose_prog.{w} r) hε h1 hy0 hsum)
  · refine le_trans ?_ (hsize.trans (h₂ _ hε))
    have h3 := ((hg.isRoutable_prog r).size_safeRouted_le (Tuple.monotone_sort _) hs
      (lineDepth D r) l).trans (Nat.mul_le_mul_left _ hB2)
    exact_mod_cast h3

section GateSet

variable {G : Type} {κ : G → Type} [∀ g, Fintype (κ g)]
  [Finite G] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]

/-- Exact-coefficient choice of words, rounds, and level for circuits over a finite gate set. -/
theorem exists_sharpClose_layers_exact (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29)
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {c : List (List (Σ g, κ g ↪ ι))}, LayersDisj gFoot c → ∀ {pos : ι → ℕ},
        Function.Injective pos → ∀ {h : ℕ}, LayersLocal gFoot pos h c → ∀ {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ g, List (RGate (κ g))) (L : ℕ)
            (hg : LineWord pos h (L * c.length) (layerWord w c) (layerSched w L c)) (r l : ℕ),
            (ε < 10 → QSpec.SharpClose.{w} (hg.ft hs r l).spec (fun _ => safeThresholdExact K)
              (wordLaw (layerWord w c)) (ε / 10)) ∧
            statDist (wordLaw (layerWord w c)) (gateSetLaw U c.flatten) ≤ ε / 2 ∧
            (((hg.ft hs r l).n + 2 : ℕ) : ℝ) ≤
              polyBound C 61 ((h + 1) * (Fintype.card ι * (c.length + 1))) ε := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_sharpClose_lineWord_exact.{w} hs ha
  clear ha
  obtain ⟨C₁, hC₁, h₁⟩ := exists_polyBound_div hC₀ (by norm_num : (1 : ℝ) ≤ 5) 57
  obtain ⟨C₂, hC₂, h₂⟩ := exists_layerWord_approx U
  obtain ⟨C, hC0, hC⟩ := polyBound_comp_exp 57 hC₁ (show 0 ≤ C₂ * 2 ^ 4 by positivity)
  refine ⟨C, hC0, fun {ι} _ _ _ {c} hd {pos} hpos {h} hc {ε} hε => ?_⟩
  obtain ⟨w, L, hw, hL, herr⟩ := h₂ c (half_pos hε)
  have hg := lineWord_layerWord hw hd hpos hc
  obtain ⟨r, l, h3, h4⟩ := h₀ hg (show 0 < ε / 2 / 5 by positivity)
  have hq := Fintype.card_pos (α := ι)
  refine ⟨w, L, hg, r, l, fun h5 => ?_, herr, (h4.trans (h₁ _ (half_pos hε))).trans
    (hC _ _ (by positivity) hε ?_)⟩
  · rw [show ε / 10 = ε / 2 / 5 by ring]
    exact h3 (by linarith)
  · set T := (h + 1) * (Fintype.card ι * (c.length + 1)) with hT
    have hsz : sizeT gFoot c ≤ 2 * T := (sizeT_le hd fun x => univ_nonempty.map).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
    have hV : (h + 1) * (Fintype.card ι * (L * c.length + 1)) ≤ T * (L + 1) := by
      calc _ ≤ (h + 1) * (Fintype.card ι * ((c.length + 1) * (L + 1))) := by
            have : (c.length + 1) * (L + 1) = L * c.length + c.length + L + 1 := by ring
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by rw [hT]; ring
    have hx : 0 ≤ (T : ℝ) / (ε / 2) := by positivity
    have h0 : 0 ≤ (sizeT gFoot c : ℝ) / (ε / 2) := by positivity
    have hlog : Real.log (2 + sizeT gFoot c / (ε / 2)) ≤ 2 * Real.log (2 + T / (ε / 2)) := by
      rw [← Nat.cast_ofNat, ← Real.log_pow]
      refine Real.log_le_log (by linarith) ?_
      have h6 : (sizeT gFoot c : ℝ) / (ε / 2) ≤ 2 * (T / (ε / 2)) := by
        rw [← mul_div_assoc]
        gcongr
        exact_mod_cast hsz
      push_cast
      nlinarith
    have hlog0 : 0 ≤ Real.log (2 + sizeT gFoot c / (ε / 2)) := Real.log_nonneg (by linarith)
    unfold polyBound
    calc _ ≤ ((T * (L + 1) : ℕ) : ℝ) := Nat.cast_le.2 hV
      _ = T * (L + 1) := by push_cast; rfl
      _ ≤ T * (C₂ * (2 * Real.log (2 + T / (ε / 2))) ^ 4) := by
          gcongr
          exact hL.trans (by gcongr)
      _ = _ := by ring

/-- **Exact-coefficient universal nearest-neighbour threshold with safe SWAPs (`> 125×` sharper)**
(Gottesman, Theorem 10.4 with Section 15.2.2) for adversarial CP faults. -/
theorem threshold_layers_safeSwap_exact (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29)
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThresholdExact K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : List (List (Σ g, κ g ↪ ι))},
        LayersDisj gFoot c → ∀ {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
          LayersLocal gFoot pos h c → ∀ {ε : ℝ}, 0 < ε →
            ∃ (w : ∀ g, List (RGate (κ g))) (L : ℕ)
              (hg : LineWord pos h (L * c.length) (layerWord w c) (layerSched w L c)) (r l : ℕ),
              (hg.ft hs r l).spec.IsSched (hg.ft hs r l).time ∧
              (hg.ft hs r l).spec.IsFull (hg.ft hs r l).time ∧
              (hg.ft hs r l).Placed Adj ∧
              (∀ {I : Type} [Fintype I] (ν : AdvNoise (hg.noisy hs r l) I),
                (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c.flatten) ≤ ε) ∧
              (((hg.ft hs r l).n + 2 : ℕ) : ℝ) ≤
                polyBound C 61 ((h + 1) * (Fintype.card ι * (c.length + 1))) ε := by
  obtain ⟨C, hC0, h₁⟩ := exists_sharpClose_layers_exact.{0} hs ha U
  refine ⟨C, hC0, fun {p} hp {ι} _ _ _ {c} hd {pos} hpos {h} hc {ε} hε => ?_⟩
  obtain ⟨w, L, hg, r, l, h2, h3, h4⟩ := h₁ hd hpos hc hε
  have hL := hg.isLines_ft hs r l
  refine ⟨w, L, hg, r, l, hL.1, hL.isFull, hL.2.2.1.2, fun {I} _ ν hν => ?_, h4⟩
  rcases lt_or_ge ε 1 with hε1 | hε1
  · obtain ⟨ν', ho, hρ⟩ := QSpec.exists_advNoise_joint hL.2.1 ν
    have h5 : statDist ν.out (wordLaw (layerWord w c)) ≤ ε / 10 :=
      le_of_eq_of_le (congrArg (statDist · (wordLaw (layerWord w c))) ho.symm)
        ((h2 (by linarith)).statDist_advNoise_le (isProbDist_wordLaw _) ν' fun L =>
          ((congrFun hρ L).le.trans (hν L)).trans hp.le)
    linarith [statDist_triangle ν.out (wordLaw (layerWord w c)) (gateSetLaw U c.flatten)]
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_gateSetLaw U _)).trans hε1

/-- **Exact-coefficient universal nearest-neighbour continuous-time Hamiltonian threshold with safe
SWAPs (`> 125×` sharper)** (Gottesman, Theorem 15.5 with Section 15.2.2): holds for every
Hamiltonian noise strength `m η ≤ safeThresholdExact K` (`≈ 7.194 × 10⁻²⁷` on two offset lines,
`≈ 4.047 × 10⁻²⁷` on two rows of the 2D square lattice), arbitrary complete complex Hilbert space
bath `H`, arbitrary mixed bath state, and `O(T log (2 + T / ε) ^ 61)` location overhead. -/
theorem threshold_hamiltonian_layers_safeSwap_exact (hs : IsSwapRule Adj s K)
    (ha : safeF K ≤ 2 ^ 29) (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ safeThresholdExact K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : List (List (Σ g, κ g ↪ ι))},
        LayersDisj gFoot c → ∀ {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
          LayersLocal gFoot pos h c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∃ (w : ∀ g, List (RGate (κ g))) (L : ℕ)
              (hg : LineWord pos h (L * c.length) (layerWord w c) (layerSched w L c)) (r l : ℕ),
              Monotone (hg.ft hs r l).listed.time ∧
              (hg.ft hs r l).listed.spec.IsSched (hg.ft hs r l).listed.time ∧
              (hg.ft hs r l).listed.spec.IsFull (hg.ft hs r l).listed.time ∧
              (hg.ft hs r l).listed.Placed Adj ∧
              SiteSpec.HamClose.{w} (u := True) (hg.ft hs r l).listed (fun _ => injOK_true _) η m
                (gateSetLaw U c.flatten) ε ∧
              (((hg.ft hs r l).listed.n + 2 : ℕ) : ℝ) ≤
                polyBound C 61 ((h + 1) * (Fintype.card ι * (c.length + 1))) ε := by
  obtain ⟨C, hC0, h₁⟩ := exists_sharpClose_layers_exact.{w} hs ha U
  refine ⟨C, hC0, fun {η} hη {m} hlt {ι} _ _ _ {c} hd {pos} hpos {h} hc {ε} hε hε1 => ?_⟩
  obtain ⟨w, L, hg, r, l, h2, h3, h4⟩ := h₁ hd hpos hc hε
  have hL := hg.isLines_ft hs r l
  have hp : (0 : ℝ) ≤ m * η := mul_nonneg m.cast_nonneg hη
  refine ⟨w, L, hg, r, l, SiteSpec.monotone_listed _, SiteSpec.isSched_listed hL.1,
    SiteSpec.isFull_listed hL.1 hL.isFull, SiteSpec.placed_listed hL.1 hL.2.2.1.2, ?_, h4⟩
  have h5 := cohClose_relist hL.1 (Tuple.monotone_sort (hg.ft hs r l).time)
    (fun _ => injOK_true _) (fun _ => injOK_true _) hp (QSpec.SharpClose.cohClose
      (fun _ => injOK_true _) ((h2 (by linarith)).anti (fun _ => hp) fun _ => hlt)
        (isProbDist_wordLaw _))
  have h6 : SiteSpec.HamClose.{w} (u := True) (hg.ft hs r l).listed (fun _ => injOK_true _) η m
      (wordLaw (layerWord w c)) (ε / 2) := by
    refine fun H _ _ _ _ _ _ hM hη hm _ ρ => (h5.statDist_of_isRegular hM hη hm ρ).trans ?_
    have h7 : ε * ε ≤ ε := mul_le_of_le_one_left hε.le hε1
    calc ε / 10 * (2 + 3 * (ε / 10)) = 1 / 5 * ε + 3 / 100 * (ε * ε) := by ring
      _ ≤ ε / 2 := by linarith
  exact add_halves ε ▸ h6.trans h3

end GateSet

end FProg

end MemTower

end HilbertMB
