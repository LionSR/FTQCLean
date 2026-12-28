/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricSpacetimePathThreshold

/-!
# Anisotropic threshold for unequal data and readout error rates

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.3 ("Counting anisotropic
self-avoiding walks"): when `p ≠ q`, a polygon with `H` spatial and `V` temporal links is
half-faulty with probability at most `a ^ H b ^ V`, `a = 2 √(p (1 - p))`,
`b = 2 √(q (1 - q))` (eq. (saw_prob)), and the polygons must be counted with these weights.

A non-backtracking walk that has just used a spatial link continues along at most three
spatial and two temporal links; after a temporal link, along at most four spatial and one
temporal link. So the weighted walk sums are governed by the step matrix
`M = [[3a, 2b], [4a, b]]`. A positive vector `(x_h, x_v)` with `M x ≤ ρ x` certifies
geometric decay at rate `ρ`; such a vector with `ρ < 1` exists exactly when
`8ab < (1 - 3a)(1 - b)` with `3a, b < 1`, that is, when `3a + b + 5ab < 1`
(`stepCertificate_explicit` gives it).

* `LabelledCycles.sum_le_of_cycle_witness_weighted`: the Peierls bound over simple cycles with
  link-dependent weights and a certificate `g` (a positive left eigenvector bound).
* `Toric.Spacetime.prob_logicalFailure_le_anisotropic`: the bound
  `P_fail ≤ 2 T L² (2 a x_h + b x_v) ρ ^ (L - 1) / (1 - ρ)`.
* `Toric.Spacetime.exists_anisotropic_threshold`: in the region above, the failure probability
  is at most `K T L² ρ ^ (L - 1)` with `ρ < 1` and `K` depending only on `p, q`.

**Local fix (constants):** DKLP leave the anisotropic count open (they suggest the de Gennes
correspondence, eq. (partition)); the region here comes from the crude non-backtracking count.
-/

open Finset

namespace LabelledCycles

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- Weighted walk sums decay at the certified rate `ρ`: if every label `j ∈ A` at `x`
satisfies `∑_{i ≠ j at x} u i g i ≤ ρ g j` and `g ≥ 1`, then the walks of length `n` after
`j` have total weight at most `ρ ^ n g j`. -/
theorem sum_walks_some_le {ends : ι → V × V} {A : Finset ι} (u g : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i ∈ A, 1 ≤ g i) {ρ : ℝ}
    (cert : ∀ j ∈ A, ∀ x, Incident ends j x →
      ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j), u i * g i ≤ ρ * g j) :
    ∀ (n : ℕ) {x : V} {j : ι}, j ∈ A → Incident ends j x →
      ∑ l ∈ walks ends A n x (some j), (l.map u).prod ≤ ρ ^ n * g j
  | 0, _, _, hj, _ => by simp [walks, hg _ hj]
  | n + 1, x, j, hjA, hj => by
    rw [walks]
    have hfilter : A.filter (fun i => Incident ends i x ∧ some j ≠ some i) =
        A.filter fun i => Incident ends i x ∧ i ≠ j :=
      filter_congr fun _ _ => by simp [eq_comm]
    rw [hfilter]
    have nonneg (l : List ι) : 0 ≤ (l.map u).prod :=
      List.prod_nonneg fun a ha => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        exact hu i
    calc _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j),
          ∑ l ∈ (walks ends A n (other ends i x) (some i)).image (List.cons i), (l.map u).prod :=
          sum_biUnion_le_sum_of_nonneg _ _ _ nonneg
      _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j),
          u i * (ρ ^ n * g i) := by
          refine sum_le_sum fun i hi => ?_
          refine (sum_image_le_sum_of_nonneg _ _ _ nonneg).trans ?_
          simp only [List.map_cons, List.prod_cons, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_walks_some_le u g hu hg cert n
            (mem_filter.mp hi).1 (incident_other ends i x)) (hu i)
      _ = ρ ^ n * ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j), u i * g i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ ρ ^ n * (ρ * g j) := by
          refine mul_le_mul_of_nonneg_left (cert j hjA x hj) ?_
          -- `ρ ≥ 0` is forced by the certificate at a label with a neighbour, or not needed
          rcases (le_or_gt 0 ρ) with hρ | hρ
          · exact pow_nonneg hρ _
          · exfalso
            have hsum : 0 ≤ ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j),
                u i * g i := sum_nonneg fun i hi =>
              mul_nonneg (hu i) (by linarith [hg i (mem_filter.mp hi).1])
            have := cert j hjA x hj
            have := hg j hjA
            nlinarith
      _ = ρ ^ (n + 1) * g j := by ring

/-- Walks of length `n + 1` from `x` have total weight at most
`ρ ^ n ∑_{i ∈ A at x} u i g i`. -/
theorem sum_walks_none_le {ends : ι → V × V} {A : Finset ι} (u g : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i ∈ A, 1 ≤ g i) {ρ : ℝ}
    (cert : ∀ j ∈ A, ∀ x, Incident ends j x →
      ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j), u i * g i ≤ ρ * g j)
    (n : ℕ) (x : V) :
    ∑ l ∈ walks ends A (n + 1) x none, (l.map u).prod ≤
      ρ ^ n * ∑ i ∈ A.filter (fun i => Incident ends i x), u i * g i := by
  rw [walks]
  have hfilter : A.filter (fun i => Incident ends i x ∧ (none : Option ι) ≠ some i) =
      A.filter fun i => Incident ends i x := filter_congr fun _ _ => by simp
  rw [hfilter]
  have nonneg (l : List ι) : 0 ≤ (l.map u).prod :=
    List.prod_nonneg fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact hu i
  calc _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x),
        ∑ l ∈ (walks ends A n (other ends i x) (some i)).image (List.cons i), (l.map u).prod :=
        sum_biUnion_le_sum_of_nonneg _ _ _ nonneg
    _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x), u i * (ρ ^ n * g i) := by
        refine sum_le_sum fun i hi => ?_
        refine (sum_image_le_sum_of_nonneg _ _ _ nonneg).trans ?_
        simp only [List.map_cons, List.prod_cons, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_walks_some_le u g hu hg cert n
          (mem_filter.mp hi).1 (incident_other ends i x)) (hu i)
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
/-- Weighted handshake: summing a function of the labels of `A` over their ends counts each
label twice. -/
theorem sum_sum_incident [Fintype V] (ends : ι → V × V) (A : Finset ι)
    (good : ∀ i ∈ A, (ends i).1 ≠ (ends i).2) (f : ι → ℝ) :
    ∑ x, ∑ i ∈ A.filter (fun i => Incident ends i x), f i = 2 * ∑ i ∈ A, f i := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, sum_const, card_incident ends i (good i hi), nsmul_eq_mul]
  norm_num

/-- The shifted geometric tail `∑_{ℓ ∈ [L, N]} ρ ^ (ℓ - 1) ≤ ρ ^ (L - 1) / (1 - ρ)`. -/
theorem sum_pow_pred_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {L N : ℕ} (hL : 1 ≤ L) :
    ∑ ℓ ∈ Ico L (N + 1), ρ ^ (ℓ - 1) ≤ ρ ^ (L - 1) / (1 - ρ) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [← sum_Ico_add' (fun ℓ => ρ ^ (ℓ - 1)) L' N 1]
  simp only [Nat.add_sub_cancel]
  exact geom_sum_Ico_le_of_lt_one h0 h1

/-- **Weighted Peierls bound over simple cycles.** Links carry weights `u`, a fixed cycle `C`
is heavy with weight at most `∏_{i ∈ C} u i`, and `g ≥ 1` certifies the decay rate `ρ < 1`
of the weighted walk sums. Then the bad sets have weight at most
`2 (∑_{i ∈ A} u i g i) ρ ^ (L - 1) / (1 - ρ)`. -/
theorem sum_le_of_cycle_witness_weighted [Fintype ι] [Finite V] (ends : ι → V × V)
    (A : Finset ι) (good : ∀ i ∈ A, (ends i).1 ≠ (ends i).2) (u g : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i ∈ A, 1 ≤ g i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (cert : ∀ j ∈ A, ∀ x, Incident ends j x →
      ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j), u i * g i ≤ ρ * g j)
    (w : Finset ι → ℝ) (hw : ∀ F, 0 ≤ w F) (bad : Finset ι → Prop) [DecidablePred bad]
    (heavy : Finset ι → Finset ι → Prop) [∀ C, DecidablePred (heavy C)] {L : ℕ} (hL : 1 ≤ L)
    (witness : ∀ F, bad F → ∃ C ⊆ A, IsSimpleCycle ends C ∧ L ≤ C.card ∧ heavy C F)
    (fixed : ∀ C ⊆ A, ∑ F with heavy C F, w F ≤ ∏ i ∈ C, u i) :
    ∑ F with bad F, w F ≤ 2 * (∑ i ∈ A, u i * g i) * ρ ^ (L - 1) / (1 - ρ) := by
  let := Fintype.ofFinite V
  let X := Ico L (Fintype.card ι + 1) ×ˢ (univ : Finset V)
  let I := X.sigma fun x => (walks ends A x.1 x.2 none).filter List.Nodup
  have nonneg (l : List ι) : 0 ≤ (l.map u).prod :=
    List.prod_nonneg fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact hu i
  calc ∑ F with bad F, w F
      ≤ ∑ F ∈ I.biUnion (fun j => univ.filter (heavy j.2.toFinset)), w F := by
        refine sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => hw F
        obtain ⟨C, hCA, cyc, long, hv⟩ := witness F (mem_filter.mp hF).2
        obtain ⟨y, l, hl, nd, hlC⟩ := exists_walk_of_isSimpleCycle cyc hCA
        refine mem_biUnion.mpr ⟨⟨(C.card, y), l⟩, mem_sigma.mpr ⟨mem_product.mpr
          ⟨mem_Ico.mpr ⟨long, Nat.lt_succ_of_le (card_le_univ C)⟩, mem_univ _⟩,
          mem_filter.mpr ⟨hl, nd⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rw [hlC]
        exact hv
    _ ≤ ∑ j ∈ I, ∑ F with heavy j.2.toFinset F, w F := sum_biUnion_le_sum_of_nonneg _ _ _ hw
    _ ≤ ∑ j ∈ I, (j.2.map u).prod := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hw', nd⟩ := mem_filter.mp (mem_sigma.mp hj).2
        rw [← List.prod_toFinset u nd]
        exact fixed _ fun i hi => subset_of_mem_walks hw' i (List.mem_toFinset.mp hi)
    _ = ∑ x ∈ X, ∑ l ∈ (walks ends A x.1 x.2 none).filter List.Nodup, (l.map u).prod :=
        sum_sigma _ _ _
    _ ≤ ∑ x ∈ X, ∑ l ∈ walks ends A x.1 x.2 none, (l.map u).prod :=
        sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun l _ _ => nonneg l
    _ ≤ ∑ x ∈ X, ρ ^ (x.1 - 1) * ∑ i ∈ A.filter (fun i => Incident ends i x.2), u i * g i := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨k, hk⟩ : ∃ k, x.1 = k + 1 :=
          ⟨x.1 - 1, by have := (mem_Ico.mp (mem_product.mp hx).1).1; omega⟩
        rw [hk, Nat.add_sub_cancel]
        exact sum_walks_none_le u g hu hg cert k x.2
    _ = ∑ ℓ ∈ Ico L (Fintype.card ι + 1), ρ ^ (ℓ - 1) * (2 * ∑ i ∈ A, u i * g i) := by
        rw [sum_product]
        refine sum_congr rfl fun ℓ _ => ?_
        dsimp only
        rw [← mul_sum, sum_sum_incident ends A good]
    _ = 2 * (∑ i ∈ A, u i * g i) * ∑ ℓ ∈ Ico L (Fintype.card ι + 1), ρ ^ (ℓ - 1) := by
        rw [← sum_mul]
        ring
    _ ≤ 2 * (∑ i ∈ A, u i * g i) * (ρ ^ (L - 1) / (1 - ρ)) := by
        refine mul_le_mul_of_nonneg_left (sum_pow_pred_le hρ0 hρ hL) ?_
        have : 0 ≤ ∑ i ∈ A, u i * g i := sum_nonneg fun i hi =>
          mul_nonneg (hu i) (by linarith [hg i hi])
        positivity
    _ = _ := (mul_div_assoc _ _ _).symm

end LabelledCycles

namespace Toric.Spacetime

variable {L T : ℕ}

/-- Every detector meets at most two readout links. -/
theorem card_readout_incident_le_two (x : Fin (T + 1) × Site L) :
    (univ.filter fun i : Location L T =>
      ¬i.isLeft ∧ LabelledCycles.Incident linkEnds i x).card ≤ 2 := by
  obtain ⟨k, v⟩ := x
  let S₁ := univ.filter fun t : Fin T => t.castSucc = k
  let S₂ := univ.filter fun t : Fin T => t.succ = k
  have h₁ : S₁.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    Fin.castSucc_inj.mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h₂ : S₂.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    Fin.succ_inj.mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have sub : (univ.filter fun i : Location L T =>
      ¬i.isLeft ∧ LabelledCycles.Incident linkEnds i (k, v)) ⊆
        (S₁ ∪ S₂).image fun t => .inr (t, v) := by
    rintro (⟨t, q⟩ | ⟨t, w⟩) hi
    · simp at hi
    · simp only [mem_filter, mem_univ, true_and, Sum.isLeft_inr, Bool.false_eq_true,
        not_false_eq_true, LabelledCycles.Incident, linkEnds, Prod.ext_iff] at hi
      refine mem_image.mpr ⟨t, ?_, ?_⟩
      · rcases hi with ⟨h, _⟩ | ⟨h, _⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [show w = v from Prod.ext h.1 h.2]
  calc _ ≤ _ := card_le_card sub
    _ ≤ (S₁ ∪ S₂).card := card_image_le
    _ ≤ S₁.card + S₂.card := card_union_le _ _
    _ ≤ 2 := by omega

/-- Every detector meets at most four spatial links. -/
theorem card_spatial_incident_le_four (hL : 2 ≤ L) (x : Fin (T + 1) × Site L) :
    (univ.filter fun i : Location L T =>
      i.isLeft ∧ LabelledCycles.Incident linkEnds i x).card ≤ 4 := by
  have h := degreeIn_spatialLinks_le_four (T := T) hL x
  unfold LabelledCycles.degreeIn spatialLinks at h
  rwa [filter_filter] at h

/-- The weight of a link: `a` for a data link, `b` for a readout link. -/
def linkWeight (a b : ℝ) : Location L T → ℝ := Sum.elim (fun _ => a) fun _ => b

private theorem sum_linkWeight (a b : ℝ) (s : Finset (Location L T)) :
    ∑ i ∈ s, linkWeight a b i =
      (s.filter fun i => i.isLeft).card * a + (s.filter fun i => ¬i.isLeft).card * b := by
  rw [← sum_filter_add_sum_filter_not s (fun i => i.isLeft)]
  congr 1
  · rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rcases i with _ | _
    · rfl
    · simp at hi
  · rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rcases i with _ | _
    · simp at hi
    · rfl

/-- The step-matrix inequalities `3 a x_h + 2 b x_v ≤ ρ x_h` and `4 a x_h + b x_v ≤ ρ x_v`
certify the weighted walk decay on the spacetime lattice. -/
theorem stepCertificate (hL : 2 ≤ L) {a b xh xv ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hxh : 0 ≤ xh) (hxv : 0 ≤ xv)
    (c₁ : 3 * a * xh + 2 * b * xv ≤ ρ * xh) (c₂ : 4 * a * xh + b * xv ≤ ρ * xv)
    (j : Location L T) (x : Fin (T + 1) × Site L) (hj : LabelledCycles.Incident linkEnds j x) :
    ∑ i ∈ univ.filter (fun i => LabelledCycles.Incident linkEnds i x ∧ i ≠ j),
      linkWeight a b i * linkWeight xh xv i ≤ ρ * linkWeight xh xv j := by
  set s := univ.filter fun i => LabelledCycles.Incident linkEnds i x ∧ i ≠ j
  have prod (i : Location L T) : linkWeight a b i * linkWeight xh xv i =
      linkWeight (a * xh) (b * xv) i := by
    rcases i with _ | _ <;> rfl
  simp only [prod, sum_linkWeight]
  have data := card_spatial_incident_le_four (T := T) hL x
  have readout := card_readout_incident_le_two (L := L) (T := T) x
  have hL' : s.filter (fun i => i.isLeft) ⊆
      (univ.filter fun i => i.isLeft ∧ LabelledCycles.Incident linkEnds i x).erase j := by
    intro i hi
    simp only [s, mem_filter, mem_univ, true_and, mem_erase] at hi ⊢
    exact ⟨hi.1.2, hi.2, hi.1.1⟩
  have hR' : s.filter (fun i => ¬i.isLeft) ⊆
      (univ.filter fun i => ¬i.isLeft ∧ LabelledCycles.Incident linkEnds i x).erase j := by
    intro i hi
    simp only [s, mem_filter, mem_univ, true_and, mem_erase] at hi ⊢
    exact ⟨hi.1.2, hi.2, hi.1.1⟩
  have cL := card_le_card hL'
  have cR := card_le_card hR'
  have pa : 0 ≤ a * xh := mul_nonneg ha hxh
  have pb : 0 ≤ b * xv := mul_nonneg hb hxv
  rcases j with ⟨t, q⟩ | ⟨t, w⟩
  · rw [card_erase_of_mem (by simpa using hj)] at cL
    have cR' : (s.filter fun i => ¬i.isLeft).card ≤ 2 :=
      (cR.trans (card_erase_le)).trans readout
    have nL : ((s.filter fun i => i.isLeft).card : ℝ) ≤ 3 := by
      have : (s.filter fun i => i.isLeft).card ≤ 3 := by omega
      exact_mod_cast this
    have nR : ((s.filter fun i => ¬i.isLeft).card : ℝ) ≤ 2 := by exact_mod_cast cR'
    change _ ≤ ρ * xh
    nlinarith
  · rw [card_erase_of_mem (by simpa using hj)] at cR
    have cL' : (s.filter fun i => i.isLeft).card ≤ 4 := (cL.trans (card_erase_le)).trans data
    have nL : ((s.filter fun i => i.isLeft).card : ℝ) ≤ 4 := by exact_mod_cast cL'
    have nR : ((s.filter fun i => ¬i.isLeft).card : ℝ) ≤ 1 := by
      have : (s.filter fun i => ¬i.isLeft).card ≤ 1 := by omega
      exact_mod_cast this
    change _ ≤ ρ * xv
    nlinarith

/-- **Anisotropic threshold bound** (DKLP §5.3). With `a = 2 √(p (1 - p))`,
`b = 2 √(q (1 - q))` and a certificate `x_h, x_v ≥ 1`, `ρ < 1` for the step matrix
`[[3a, 2b], [4a, b]]`, minimum-weight decoding of `T` noisy rounds fails with probability at
most `2 T L² (2 a x_h + b x_v) ρ ^ (L - 1) / (1 - ρ)`. -/
theorem prob_logicalFailure_le_anisotropic {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q) {xh xv ρ : ℝ}
    (hxh : 1 ≤ xh) (hxv : 1 ≤ xv) (hρ : ρ < 1)
    (c₁ : 3 * (2 * Real.sqrt (p * (1 - p))) * xh + 2 * (2 * Real.sqrt (q * (1 - q))) * xv ≤
      ρ * xh)
    (c₂ : 4 * (2 * Real.sqrt (p * (1 - p))) * xh + 2 * Real.sqrt (q * (1 - q)) * xv ≤
      ρ * xv) :
    ∑ F with logicalFailure cut h v F, w F ≤
      2 * T * L ^ 2 * (2 * (2 * Real.sqrt (p * (1 - p))) * xh +
        2 * Real.sqrt (q * (1 - q)) * xv) * ρ ^ (L - 1) / (1 - ρ) := by
  set α := 2 * Real.sqrt (p * (1 - p))
  set β := 2 * Real.sqrt (q * (1 - q))
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hρ0 : 0 ≤ ρ := by nlinarith
  have bound := LabelledCycles.sum_le_of_cycle_witness_weighted linkEnds univ
    (fun i _ => linkEnds_ne hL i) (linkWeight α β) (linkWeight xh xv)
    (fun i => by rcases i with _ | _ <;> assumption) (fun i _ => by
      rcases i with _ | _ <;> assumption) hρ0 hρ
    (fun j _ x hj => stepCertificate hL hα hβ (by linarith) (by linarith) c₁ c₂ j x hj)
    w noise.nonneg (fun F => logicalFailure cut h v F = true)
    (fun C F => setCost h v C ≤ 2 * setCost h v (C ∩ F)) (L := L) (by omega) ?witness ?fixed
  · refine bound.trans (le_of_eq ?_)
    have total : ∑ i : Location L T, linkWeight α β i * linkWeight xh xv i =
        T * L ^ 2 * (2 * α * xh + β * xv) := by
      simp only [Fintype.sum_sum_type, linkWeight, Sum.elim_inl, Sum.elim_inr, sum_const,
        card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, nsmul_eq_mul, Edge,
        Site]
      push_cast
      ring
    rw [total]
    ring
  case witness =>
    intro F bad
    obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h v bad
    exact ⟨C, subset_univ C, cyc, long.trans (setCost_one_zero_le_card C), heavy⟩
  case fixed =>
    intro C _
    refine (half_weight_odds_bound noise h v C hb (fun i _ => noise.rate_nonneg i)
      (fun i _ => by cases i <;> assumption)).trans (le_of_eq ?_)
    refine prod_congr rfl fun i _ => ?_
    rcases i with _ | _ <;> rfl

/-- The explicit certificate for the step matrix `[[3a, 2b], [4a, b]]`: with
`D = 1 - 3a - b - 5ab > 0`, the vector `x = ((1 + b) / D, (1 + a) / D)` solves `M x = x - 1`,
so `M x ≤ ρ x` for `ρ = 1 - D / (1 + max a b)`. -/
theorem stepCertificate_explicit {a b : ℝ} (ha : 0 ≤ a)
    (hD : 0 < 1 - 3 * a - b - 5 * a * b) :
    3 * a * ((1 + b) / (1 - 3 * a - b - 5 * a * b)) +
        2 * b * ((1 + a) / (1 - 3 * a - b - 5 * a * b)) ≤
      (1 - (1 - 3 * a - b - 5 * a * b) / (1 + max a b)) *
        ((1 + b) / (1 - 3 * a - b - 5 * a * b)) ∧
    4 * a * ((1 + b) / (1 - 3 * a - b - 5 * a * b)) +
        b * ((1 + a) / (1 - 3 * a - b - 5 * a * b)) ≤
      (1 - (1 - 3 * a - b - 5 * a * b) / (1 + max a b)) *
        ((1 + a) / (1 - 3 * a - b - 5 * a * b)) := by
  set D := 1 - 3 * a - b - 5 * a * b with hDdef
  have hm : 0 < 1 + max a b := by positivity
  have e₁ : 3 * a * ((1 + b) / D) + 2 * b * ((1 + a) / D) = (1 + b) / D - 1 := by
    field_simp
    ring
  have e₂ : 4 * a * ((1 + b) / D) + b * ((1 + a) / D) = (1 + a) / D - 1 := by
    field_simp
    ring
  have f (c : ℝ) : (1 - D / (1 + max a b)) * ((1 + c) / D) =
      (1 + c) / D - (1 + c) / (1 + max a b) := by
    field_simp
  rw [e₁, e₂, f, f]
  constructor
  · have : (1 + b) / (1 + max a b) ≤ 1 :=
      (div_le_one hm).mpr (by linarith [le_max_right a b])
    linarith
  · have : (1 + a) / (1 + max a b) ≤ 1 :=
      (div_le_one hm).mpr (by linarith [le_max_left a b])
    linarith

/-- **Anisotropic threshold** (DKLP §5.3). Write `a = 2 √(p (1 - p))`, `b = 2 √(q (1 - q))`.
If `3a + b + 5ab < 1`, there are `ρ < 1` and `K`, depending only on `p` and `q`, such that
minimum-weight decoding of `T` noisy rounds of the `L × L` toric code fails with probability
at most `K T L² ρ ^ (L - 1)`. Explicitly `ρ = 1 - D / (1 + max a b)` and
`K = 2 (2a (1 + b) + b (1 + a)) (1 + max a b) / D²` with `D = 1 - 3a - b - 5ab`. The
condition is the Perron root of `[[3a, 2b], [4a, b]]` lying below one. -/
theorem exists_anisotropic_threshold {p q : ℝ}
    (hr : 3 * (2 * Real.sqrt (p * (1 - p))) + 2 * Real.sqrt (q * (1 - q)) +
      5 * (2 * Real.sqrt (p * (1 - p))) * (2 * Real.sqrt (q * (1 - q))) < 1) :
    ∃ ρ K : ℝ, ρ < 1 ∧ ∀ (L T : ℕ) (w : Finset (Location L T) → ℝ),
      IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)) → 2 ≤ L →
      ∀ (cut : Site L) (h v : ℕ) (r : ℝ), 1 ≤ r → p * r ^ (2 * h) = 1 - p →
        q * r ^ (2 * v) = 1 - q →
        ∑ F with logicalFailure cut h v F, w F ≤ K * T * L ^ 2 * ρ ^ (L - 1) := by
  set a := 2 * Real.sqrt (p * (1 - p))
  set b := 2 * Real.sqrt (q * (1 - q))
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  set D := 1 - 3 * a - b - 5 * a * b with hDdef
  have hD : 0 < D := by linarith
  have hD1 : D ≤ 1 := by nlinarith
  set m := max a b
  have hm : 0 < 1 + m := by positivity
  have hρ : 1 - D / (1 + m) < 1 := by
    have : 0 < D / (1 + m) := div_pos hD hm
    linarith
  refine ⟨1 - D / (1 + m), 2 * (2 * a * (1 + b) + b * (1 + a)) * (1 + m) / D ^ 2, hρ,
    fun L T w noise hL cut h v r hr1 oh ov => ?_⟩
  obtain ⟨c₁, c₂⟩ := stepCertificate_explicit ha hD
  have hxh : 1 ≤ (1 + b) / D := (one_le_div hD).mpr (by linarith)
  have hxv : 1 ≤ (1 + a) / D := (one_le_div hD).mpr (by linarith)
  refine (prob_logicalFailure_le_anisotropic noise hL cut h v hr1 oh ov hxh hxv hρ
    c₁ c₂).trans
    (le_of_eq ?_)
  have hsub : 1 - (1 - D / (1 + m)) = D / (1 + m) := by ring
  rw [hsub]
  field_simp
  simp only [a, b]
  ring

/-- Equivalence between the step-matrix threshold condition `3a + b + 5ab < 1` and the
closed-form block inequality `a (3 + 4 u) < 1` with `u = 2 b / (1 - b)`
(`docs/new-results/leakage-surface.tex`, Theorem `thm:aniso`(b)). -/
theorem anisotropic_closed_form_iff {a b : ℝ} (hb1 : b < 1) :
    3 * a + b + 5 * a * b < 1 ↔ a * (3 + 4 * (2 * b / (1 - b))) < 1 := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hEq : a * (3 + 4 * (2 * b / (1 - b))) = (3 * a + 5 * a * b) / (1 - b) := by
    field_simp
    ring
  rw [hEq, div_lt_one h1b]
  constructor <;> intro h <;> linarith

/-- **Tail condition (`q → 1 / 2`)** (`docs/new-results/leakage-surface.tex`,
Corollary `cor:tail`): whenever `0 ≤ q < 1 / 2` and `0 ≤ p < (1 / 2 - q) ^ 4 / 64`, the
anisotropic step-matrix condition `3a + b + 5ab < 1` holds with `a = 2 √(p (1 - p))`,
`b = 2 √(q (1 - q))`. -/
theorem anisotropic_tail_condition {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq : q < 1 / 2)
    (hp : p < (1 / 2 - q) ^ 4 / 64) :
    3 * (2 * Real.sqrt (p * (1 - p))) + 2 * Real.sqrt (q * (1 - q)) +
      5 * (2 * Real.sqrt (p * (1 - p))) * (2 * Real.sqrt (q * (1 - q))) < 1 := by
  set ε := 1 / 2 - q with hεdef
  have hε0 : 0 < ε := by linarith
  have hεle : ε ≤ 1 / 2 := by linarith
  set a := 2 * Real.sqrt (p * (1 - p))
  set b := 2 * Real.sqrt (q * (1 - q))
  have hb_le : b ≤ 1 - 2 * ε ^ 2 := by
    have h12 : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
    have hq_id : 4 * (q * (1 - q)) = 1 - 4 * ε ^ 2 := by rw [hεdef]; ring
    have hsq : b ^ 2 ≤ (1 - 2 * ε ^ 2) ^ 2 := by
      have hq1 : 0 ≤ q * (1 - q) := by nlinarith
      calc b ^ 2 = 4 * Real.sqrt (q * (1 - q)) ^ 2 := by ring
        _ = 4 * (q * (1 - q)) := by rw [Real.sq_sqrt hq1]
        _ = 1 - 4 * ε ^ 2 := hq_id
        _ ≤ (1 - 2 * ε ^ 2) ^ 2 := by nlinarith [sq_nonneg (ε ^ 2)]
    nlinarith [sq_nonneg (b - (1 - 2 * ε ^ 2)), sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg ε]
  have ha_lt : a < ε ^ 2 / 4 := by
    have hp1 : p * (1 - p) ≤ p := by nlinarith
    have hsqrt : Real.sqrt (p * (1 - p)) < ε ^ 2 / 8 := by
      have h1 : Real.sqrt (p * (1 - p)) ≤ Real.sqrt p := Real.sqrt_le_sqrt hp1
      have h2 : Real.sqrt p < Real.sqrt ((ε ^ 2 / 8) ^ 2) :=
        Real.sqrt_lt_sqrt hp0 (by linarith [show (ε ^ 2 / 8) ^ 2 = ε ^ 4 / 64 by ring])
      rw [Real.sqrt_sq (by positivity)] at h2
      exact lt_of_le_of_lt h1 h2
    linarith
  have ha0 : 0 ≤ a := by positivity
  have h35 : 3 + 5 * b ≤ 8 := by linarith
  have hprod : a * (3 + 5 * b) < 2 * ε ^ 2 := by
    calc a * (3 + 5 * b) ≤ a * 8 := mul_le_mul_of_nonneg_left h35 ha0
      _ < (ε ^ 2 / 4) * 8 := by linarith
      _ = 2 * ε ^ 2 := by ring
  linarith

/-- **Anisotropic tail threshold (`q → 1 / 2`)** (`docs/new-results/leakage-surface.tex`,
Corollary `cor:tail`): for every readout error rate `0 ≤ q < 1 / 2` and every data error rate
`0 ≤ p < (1 / 2 - q) ^ 4 / 64`, minimum-weight decoding of `T` noisy rounds of the `L × L` toric
code achieves geometric failure decay `K * T * L ^ 2 * ρ ^ (L - 1)` with `ρ < 1` (hence tending
to `0` as `L → ∞` for any polynomial `T(L)`). -/
theorem exists_anisotropic_threshold_of_tail {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hq : q < 1 / 2) (hp : p < (1 / 2 - q) ^ 4 / 64) :
    ∃ ρ K : ℝ, ρ < 1 ∧ ∀ (L T : ℕ) (w : Finset (Location L T) → ℝ),
      IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)) → 2 ≤ L →
      ∀ (cut : Site L) (h v : ℕ) (r : ℝ), 1 ≤ r → p * r ^ (2 * h) = 1 - p →
        q * r ^ (2 * v) = 1 - q →
        ∑ F with logicalFailure cut h v F, w F ≤ K * T * L ^ 2 * ρ ^ (L - 1) :=
  exists_anisotropic_threshold (anisotropic_tail_condition hp0 hq0 hq hp)

end Toric.Spacetime
