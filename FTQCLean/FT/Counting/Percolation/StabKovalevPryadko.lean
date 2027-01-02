/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.KovalevPryadkoPercolation
import FTQCLean.FT.Counting.Percolation.KovalevPryadkoTheorem2
import FTQCLean.Symplectic.Restriction

/-!
# Kovalev–Pryadko Theorems 1, 2, and Consequence `K4` for general (non-CSS) stabilizer codes

This file lifts the sharp site-percolation erasure threshold (Theorem 1, `K3`), the LDPC rate
ceiling (Consequence `K4`), and the sharp depolarizing / maximum-likelihood threshold (Theorem 2,
`K5`) of Kovalev and Pryadko (arXiv:1208.2317v2) from CSS codes to **arbitrary (not necessarily
CSS) `(r, c)`-LDPC stabilizer codes** `S : StabCode ι`:

1. **General stabilizer adjacency graph & KP Lemma 1** (`stabAdjGraph`,
   `degree_stabAdjGraph_le`, `StabCode.exists_connected_logical_component`, `symp_weight_swap`):
   for checks `G : ρ → Symp ι F2` generating `S.hat` with Pauli weights `≤ r` and qubit
   check-degrees `≤ c`, the qubit-adjacency graph `stabAdjGraph G` has maximum degree
   `≤ (r - 1) * c`, and every nontrivial logical operator `e ∈ Symp.dual S.hat \ S.hat` has an
   isolated connected component `C ⊆ Symp.support e` whose restriction `Symp.restrict C e` is
   itself a nontrivial logical operator (hence `d ≤ C.card` whenever `S.DistGE d`).

2. **General stabilizer KP Theorem 1 & Consequence `K4`** (no CSS assumption and no CSS union-bound
   factor of 2):
   - `StabCode.prob_not_correctsErasure_iid_le_of_ldpc_sharp`: under i.i.d. erasures at any
     `0 ≤ p < ((r - 1) * c - 1)⁻¹`,
     `Pr[¬ S.CorrectsErasure E] ≤ |ι| * ((1 - p)² (z - 1) / (z - 2)²) * sitePercRate z p ^ d`.
   - `StabCode.rate_le_one_sub_two_mul_add_sitePercRate`,
     `StabCode.limsup_rate_le_one_sub_two_div_pred`,
     `StabCode.limsup_rate_le_one_sub_two_div_pred_of_superlog`,
     `StabCode.tendsto_rate_zero_of_adjDeg_three`:
     `limsup (k_m / n_m) ≤ 1 - 2 / ((r - 1) * c - 1)` for every general `(r, c)`-LDPC stabilizer
     code family with superlogarithmic (or power-law) distance, and `k_m / n_m → 0` when
     `(r - 1) * c = 3`.

3. **General stabilizer KP Theorem 2 (exact `4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}`)**:
   - `sum_depolWeight_support_marginal`: under the i.i.d. single-qubit depolarizing law
     `depolWeight p`, the Pauli support `Symp.support e` is **exactly** i.i.d. Bernoulli(`p`).
   - `StabCode.IsMinWeightSyn`, `StabCode.IsClusterHalvingSyn`, `StabCode.IsMLSyn`,
     `StabCode.minWeightSynDecoder`, `StabCode.mlSynDecoder`, `StabCode.IsMLSyn.prob_fail_le`:
     general symplectic syndrome decoding, cluster-halving of minimum-Pauli-weight decoding, and
     exact symplectic ML optimality.
   - `StabCode.IsClusterHalvingSyn.prob_depolFail_le_of_ldpc_kp`,
     `StabCode.IsMLSyn.prob_depolFail_le_of_ldpc_kp`,
     `StabCode.tendsto_depolMLFail_zero_of_ldpc_kp`, and
     `StabCode.tendsto_depolMLFail_zero_of_superlog_kp`: for every general `(r, c)`-LDPC stabilizer
     code under depolarizing noise `p ∈ [0, 1 / 2]` with
     `4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}` (`z = (r - 1) c ≥ 3`, `p₀ = (z - 1)⁻¹`), both
     minimum-Pauli-weight / cluster-halving and full symplectic ML decoding have failure
     probability at most `|ι| / ((z - 2) (1 - kpPauliRate z p)) * kpPauliRate z p ^ d`, tending
     to `0` for superlogarithmic/power-law distance.

## References

* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, PRA 87, 020304 (2013), arXiv:1208.2317v2, Lemma 1, Lemma 2, Theorem 1, Consequence
  (rate bound), and Theorem 2.
-/

open Finset

/-! ### Part 1: General stabilizer adjacency graph, KP Lemma 1, and symplectic weight swap -/

section StabGraph

variable {ρ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Qubit-adjacency graph of a general stabilizer check family `G : ρ → Symp ι F2`: two distinct
qubits are adjacent iff some check `G k` acts nontrivially on both. -/
def stabAdjGraph (G : ρ → Symp ι F2) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ∃ k : ρ, u ∈ Symp.support (G k) ∧ v ∈ Symp.support (G k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ ⟨hu, hv⟩ => ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Degree bound for `stabAdjGraph G`: if every check has Pauli weight at most `r` and every qubit
participates in at most `c` checks, then every vertex of `stabAdjGraph G` has degree at most
`(r - 1) * c`. -/
theorem degree_stabAdjGraph_le [Fintype ρ] (G : ρ → Symp ι F2)
    [DecidableRel (stabAdjGraph G).Adj] {r c : ℕ}
    (hrow : ∀ k : ρ, Symp.weight (G k) ≤ r)
    (hcol : ∀ i : ι, (univ.filter fun k : ρ => i ∈ Symp.support (G k)).card ≤ c) (u : ι) :
    ((stabAdjGraph G).neighborFinset u).card ≤ (r - 1) * c := by
  have hsub : (stabAdjGraph G).neighborFinset u ⊆
      (univ.filter fun k : ρ => u ∈ Symp.support (G k)).biUnion
        fun k => (Symp.support (G k)).erase u := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    obtain ⟨hne, k, hu, hv'⟩ := hv
    exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hu⟩, mem_erase.mpr ⟨hne.symm, hv'⟩⟩
  calc ((stabAdjGraph G).neighborFinset u).card
      ≤ ((univ.filter fun k : ρ => u ∈ Symp.support (G k)).biUnion
          fun k => (Symp.support (G k)).erase u).card := card_le_card hsub
    _ ≤ ∑ k ∈ univ.filter (fun k : ρ => u ∈ Symp.support (G k)),
          ((Symp.support (G k)).erase u).card := card_biUnion_le
    _ ≤ ∑ _k ∈ univ.filter (fun k : ρ => u ∈ Symp.support (G k)), (r - 1) := by
        refine sum_le_sum fun k hk => ?_
        have hu : u ∈ Symp.support (G k) := (mem_filter.mp hk).2
        have hw : (Symp.support (G k)).card ≤ r := hrow k
        rw [card_erase_of_mem hu]
        omega
    _ = (univ.filter fun k : ρ => u ∈ Symp.support (G k)).card * (r - 1) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ c * (r - 1) := Nat.mul_le_mul_right (r - 1) (hcol u)
    _ = (r - 1) * c := Nat.mul_comm _ _

omit [DecidableEq ι] in
/-- Restriction to `A` does not change the pairing with `g` if `A` contains every qubit on which
both `g` and `e` act. -/
theorem symp_form_restrict_of_inter_subset {g e : Symp ι F2} {A : Set ι} [DecidablePred (· ∈ A)]
    (h : ∀ i ∈ Symp.support g, i ∈ Symp.support e → i ∈ A) :
    Symp.form g (Symp.restrict A e) = Symp.form g e := by
  have h0 : Symp.form g (e - Symp.restrict A e) = 0 := by
    refine Symp.form_eq_zero_of_disjoint (s := (Symp.support g : Set ι)) disjoint_compl_right
      (fun i hi => Symp.notMem_support.1 hi) fun i hi => ?_
    by_cases hiA : i ∈ A
    · simp [hiA]
    · have he := Symp.notMem_support.1 fun he => hiA (h i (not_not.1 hi) he)
      simp [hiA, he.1, he.2]
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

omit [DecidableEq ι] in
/-- The pairing of `g` with the restriction of `e` to a set of qubits on which `g` does not act
vanishes. -/
theorem symp_form_restrict_of_disjoint {g e : Symp ι F2} {A : Set ι} [DecidablePred (· ∈ A)]
    (h : ∀ i ∈ Symp.support g, i ∉ A) : Symp.form g (Symp.restrict A e) = 0 :=
  Symp.form_eq_zero_of_disjoint (s := (Symp.support g : Set ι)) (t := A)
    (Set.disjoint_left.2 h) (fun _ hi => Symp.notMem_support.1 hi)
    (Symp.restrict_mem_supported _ _)

/-- Restricting a symplectic vector to a subset `C` isolated from
`Symp.support e \ C` in `stabAdjGraph G` preserves commutation with every check `G k`. -/
theorem symp_form_restrict_eq_zero_of_isolated (G : ρ → Symp ι F2) {C : Finset ι} {e : Symp ι F2}
    (hiso : ∀ u ∈ C, ∀ v ∈ Symp.support e \ C, ¬ (stabAdjGraph G).Adj u v)
    (k : ρ) (hk : Symp.form (G k) e = 0) :
    Symp.form (G k) (Symp.restrict (C : Set ι) e) = 0 := by
  by_cases hhit : ∃ u ∈ C, u ∈ Symp.support (G k)
  · obtain ⟨u, huC, huG⟩ := hhit
    refine (symp_form_restrict_of_inter_subset fun i hiG hie => ?_).trans hk
    by_contra hiC
    exact hiso u huC i (mem_sdiff.mpr ⟨hie, hiC⟩) ⟨fun h => hiC (h ▸ huC), k, huG, hiG⟩
  · push Not at hhit
    exact symp_form_restrict_of_disjoint fun i hiG hiC => hhit i hiC hiG

omit [DecidableEq ι] in
/-- A symplectic vector is the sum of its restrictions to disjoint sets covering its support. -/
theorem sum_symp_restrict_eq_self {κ : Type*} (𝒜 : Finset κ) (A : κ → Set ι)
    [∀ a, DecidablePred (· ∈ A a)] (e : Symp ι F2)
    (hcover : ∀ i ∈ Symp.support e, ∃ a ∈ 𝒜, i ∈ A a)
    (huniq : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ i ∈ A a, i ∈ A b → a = b) :
    ∑ a ∈ 𝒜, Symp.restrict (A a) e = e := by
  classical
  funext j
  have hr : ∀ a, Symp.restrict (A a) e j = if Sum.elim id id j ∈ A a then e j else 0 := fun a => by
    cases j <;> rfl
  simp_rw [Finset.sum_apply, hr]
  by_cases hi : Sum.elim id id j ∈ Symp.support e
  · obtain ⟨a, ha, hia⟩ := hcover _ hi
    rw [sum_eq_single a (fun b hb hne => ite_eq_right fun hib => hne (huniq b hb a ha _ hib hia))
      fun h => (h ha).elim, ite_eq_left hia]
  · have h0 : e j = 0 := by
      cases j
      exacts [(Symp.notMem_support.1 hi).1, (Symp.notMem_support.1 hi).2]
    simp [h0]

/-- Two connected components of the same induced subgraph that share a vertex are equal. -/
theorem _root_.SimpleGraph.eq_of_mem_image_componentOf {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S a b : Finset V} (ha : a ∈ S.image (H.componentOf S))
    (hb : b ∈ S.image (H.componentOf S)) {w : V} (hwa : w ∈ a) (hwb : w ∈ b) : a = b := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp ha
  obtain ⟨v, _, rfl⟩ := mem_image.mp hb
  by_contra hne
  exact Finset.disjoint_left.mp (SimpleGraph.disjoint_componentOf_of_ne hne) hwa hwb

/-- **Kovalev–Pryadko Lemma 1 for general stabilizer codes**: if `G : ρ → Symp ι F2` generates
`S.hat` and `e ∈ Symp.dual S.hat \ S.hat` is any nontrivial logical operator, then `Symp.support e`
has an isolated connected component `C` in `stabAdjGraph G` whose restriction
`Symp.restrict (C : Set ι) e` is itself a nontrivial logical operator (`∈ Symp.dual S.hat \ S.hat`).
-/
theorem _root_.StabCode.exists_connected_logical_component (S : StabCode ι)
    {G : ρ → Symp ι F2} (hG : Submodule.span F2 (Set.range G) = S.hat) {e : Symp ι F2}
    (hdual : e ∈ Symp.dual S.hat) (hnot : e ∉ S.hat) :
    ∃ C : Finset ι,
      C ⊆ Symp.support e ∧
      (stabAdjGraph G).IsConnectedFinset C ∧
      (∀ u ∈ C, ∀ v ∈ Symp.support e \ C, ¬ (stabAdjGraph G).Adj u v) ∧
      Symp.restrict (C : Set ι) e ∈ Symp.dual S.hat ∧
      Symp.restrict (C : Set ι) e ∉ S.hat := by
  set 𝒞 := (Symp.support e).image (SimpleGraph.componentOf (stabAdjGraph G) (Symp.support e))
  have hsum : ∑ C ∈ 𝒞, Symp.restrict (C : Set ι) e = e :=
    sum_symp_restrict_eq_self _ _ _
      (fun i hi => ⟨_, mem_image_of_mem _ hi, SimpleGraph.self_mem_componentOf hi⟩)
      fun a ha b hb i hia hib => SimpleGraph.eq_of_mem_image_componentOf ha hb hia hib
  have hex : ∃ C ∈ 𝒞, Symp.restrict (C : Set ι) e ∉ S.hat := by
    by_contra hall
    push Not at hall
    exact hnot (hsum ▸ S.hat.sum_mem hall)
  obtain ⟨C, hCmem, hCnot⟩ := hex
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hCmem
  have hsub := SimpleGraph.componentOf_subset (stabAdjGraph G) (Symp.support e) u
  have hconn := SimpleGraph.isConnectedFinset_componentOf (G := stabAdjGraph G) hu
  have hiso := SimpleGraph.componentOf_isolated (G := stabAdjGraph G) (S := Symp.support e) (u := u)
  have hCdual : Symp.restrict ((SimpleGraph.componentOf (stabAdjGraph G) (Symp.support e) u :
      Finset ι) : Set ι) e ∈ Symp.dual S.hat := by
    rw [Symp.mem_dual]
    intro v hv
    rw [← hG] at hv
    refine Submodule.span_induction
      (p := fun w _ => Symp.form w (Symp.restrict
        ((SimpleGraph.componentOf (stabAdjGraph G) (Symp.support e) u : Finset ι) : Set ι) e) = 0)
      (fun w hw => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
      (fun r a _ ha => by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hv
    obtain ⟨k, rfl⟩ := hw
    have hk : Symp.form (G k) e = 0 :=
      (Symp.mem_dual.1 hdual) (G k) (hG ▸ Submodule.subset_span ⟨k, rfl⟩)
    exact symp_form_restrict_eq_zero_of_isolated G hiso k hk
  exact ⟨_, hsub, hconn, hiso, hCdual, hCnot⟩

/-- Symplectic Pauli-weight swap inequality on any cluster `C ⊆ Symp.support (e + c)`:
`Symp.weight (c + Symp.restrict C (e + c)) + C.card ≤ Symp.weight c + 2 * (C ∩ Symp.support e).card`
(valid for arbitrary Pauli vectors `e, c : Symp ι F2`, including distinct non-identity Paulis on
the same qubit). -/
theorem symp_weight_swap {C : Finset ι} {e c : Symp ι F2}
    (hC : C ⊆ Symp.support (e + c)) :
    Symp.weight (c + Symp.restrict (C : Set ι) (e + c)) + C.card ≤
      Symp.weight c + 2 * (C ∩ Symp.support e).card := by
  have hc' : Symp.support (c + Symp.restrict (C : Set ι) (e + c)) ⊆
      Symp.support c \ C ∪ C ∩ Symp.support e := by
    intro i hi
    by_cases hiC : i ∈ C
    · have h : ∀ j : ι ⊕ ι, Sum.elim id id j = i →
          (c + Symp.restrict (C : Set ι) (e + c)) j = e j := fun j hj => by
        have : Symp.restrict (C : Set ι) (e + c) j = (e + c) j := by
          have hjC : Sum.elim id id j ∈ C := hj ▸ hiC
          cases j <;> exact ite_eq_left hjC
        rw [Pi.add_apply, this, Pi.add_apply, add_left_comm, F2.add_self, add_zero]
      rw [Symp.mem_support, h (Sum.inl i) rfl, h (Sum.inr i) rfl, ← Symp.mem_support] at hi
      exact mem_union_right _ (mem_inter.2 ⟨hiC, hi⟩)
    · refine mem_union_left _ (mem_sdiff.2 ⟨?_, hiC⟩)
      simpa [Symp.mem_support, hiC] using hi
  have hCsub : C ⊆ Symp.support c ∩ C ∪ C ∩ Symp.support e := by
    intro i hiC
    by_cases hie : i ∈ Symp.support e
    · exact mem_union_right _ (mem_inter.2 ⟨hiC, hie⟩)
    · have h0 := Symp.notMem_support.1 hie
      have hic := Symp.mem_support.1 (hC hiC)
      simp only [Pi.add_apply, h0.1, h0.2, zero_add, ← Symp.mem_support] at hic
      exact mem_union_left _ (mem_inter.2 ⟨hic, hiC⟩)
  have h1 := (card_le_card hc').trans (card_union_le _ _)
  have h2 := (card_le_card hCsub).trans (card_union_le _ _)
  have h3 := card_sdiff_add_card_inter (Symp.support c) C
  simp only [Symp.weight]
  omega

end StabGraph

/-! ### Part 2: General stabilizer KP Theorem 1 and Consequence `K4` (rate ceiling) -/

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 1 for general (non-CSS) `(r, c)`-LDPC stabilizer codes**:
if `S : StabCode ι` is generated by checks `G : ρ → Symp ι F2` with Pauli weights `≤ r` and qubit
check-degrees `≤ c` (`z = (r - 1) * c ≥ 3`) and has distance `S.DistGE d` (`1 ≤ d`), then under
i.i.d. erasures at any `0 ≤ p < (z - 1)⁻¹`,
`Pr[¬ S.CorrectsErasure E] ≤ |ι| * ((1 - p)² (z - 1) / (z - 2)²) * sitePercRate z p ^ d`. -/
theorem prob_not_correctsErasure_iid_le_of_ldpc_sharp {ρ : Type*} [Fintype ρ] (S : StabCode ι)
    {G : ρ → Symp ι F2} (hG : Submodule.span F2 (Set.range G) = S.hat) {r c d : ℕ}
    (hrow : ∀ k : ρ, Symp.weight (G k) ≤ r)
    (hcol : ∀ i : ι, (univ.filter fun k : ρ => i ∈ Symp.support (G k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : S.DistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    ∑ E with ¬ S.CorrectsErasure E, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d := by
  have hp1 : p ≤ 1 := hp.le.trans (Nat.cast_inv_le_one _)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun E hE => ?_) fun E _ _ =>
      faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) E)
    ((stabAdjGraph G).sum_faultWeight_exists_connected_subset_le_sitePercRate hrc hd1
      (degree_stabAdjGraph_le G hrow hcol) hp0 hp)
  · have hnot : ¬ S.CorrectsErasure E := (mem_filter.mp hE).2
    rw [correctsErasure_iff_symp] at hnot
    have hex : ∃ e ∈ Symp.dual S.hat ⊓ Symp.supported (E : Set ι), e ∉ S.hat := by
      by_contra hall
      push Not at hall
      exact hnot fun e he => hall e he
    obtain ⟨e, ⟨hdual, hsupp⟩, henot⟩ := hex
    obtain ⟨C, hCe, hCconn, _, hCdual, hCnot⟩ :=
      S.exists_connected_logical_component hG hdual henot
    have hdC : d ≤ C.card := by
      by_contra hlt
      push Not at hlt
      have hw : Symp.weight (Symp.restrict (C : Set ι) e) = C.card := by
        rw [Symp.weight, Symp.support_restrict]
        have hEq : (Symp.support e).filter (· ∈ (C : Set ι)) = C := by
          ext i; simp only [mem_filter, SetLike.mem_coe]
          exact ⟨fun h => h.2, fun h => ⟨hCe h, h⟩⟩
        rw [hEq]
      exact hCnot ((distGE_iff_symp.1 hd) _ hCdual (by omega))
    have hCE : C ⊆ E := by
      intro i hiC
      by_contra hiE
      have h0 : e (Sum.inl i) = 0 ∧ e (Sum.inr i) = 0 := hsupp i (by simpa using hiE)
      exact (Symp.notMem_support.2 h0) (hCe hiC)
    exact mem_filter.mpr ⟨mem_univ E, C, hdC, hCconn, hCE⟩

/-- **Finite-`n` Kovalev–Pryadko rate bound for general (non-CSS) `(r, c)`-LDPC stabilizer codes**:
`k / n ≤ 1 - 2 p + 2 n ((1 - p)² (z - 1) / (z - 2)²) sitePercRate z p ^ d` for `z = (r - 1) c ≥ 3`
and `0 ≤ p < (z - 1)⁻¹`. -/
theorem rate_le_one_sub_two_mul_add_sitePercRate {ρ : Type*} [Fintype ρ] (S : StabCode ι)
    (hn : 0 < Fintype.card ι) {G : ρ → Symp ι F2} (hG : Submodule.span F2 (Set.range G) = S.hat)
    {r c d : ℕ}
    (hrow : ∀ k : ρ, Symp.weight (G k) ≤ r)
    (hcol : ∀ i : ι, (univ.filter fun k : ρ => i ∈ Symp.support (G k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : S.DistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    (S.numLogical : ℝ) / (Fintype.card ι : ℝ) ≤
      1 - 2 * p + 2 * (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d := by
  classical
  have hp2 : p ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (((r - 1) * c - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ (r - 1) * c - 1 by omega)
    have hinv : ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h2
    exact hp.le.trans hinv
  have hcap := S.rate_le_erasure_capacity hn hp0 hp2
  have hfail := S.prob_not_correctsErasure_iid_le_of_ldpc_sharp hG hrow hcol hrc hd hd1 hp0 hp
  linarith

/-- **Kovalev–Pryadko Consequence (`K4`) for general (non-CSS) `(r, c)`-LDPC stabilizer codes**:
for any family of `(r, c)`-LDPC stabilizer codes with `z = (r - 1) * c ≥ 3` whose distance grows
fast enough that `|ι m| * ρ ^ (d m) → 0` for every `ρ ∈ [0, 1)`,
`limsup (k_m / n_m) ≤ 1 - 2 / ((r - 1) * c - 1)`. -/
theorem limsup_rate_le_one_sub_two_div_pred {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (hn : ∀ m, 0 < Fintype.card (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.limsup (fun m => ((S m).numLogical : ℝ) / (Fintype.card (ιF m) : ℝ)) Filter.atTop ≤
      1 - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) := by
  refine limsup_le_one_sub_two_div_of_forall_le (n := fun m => Fintype.card (ιF m)) (d := d) hrc
    (fun p => 2 * ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2))
    (fun m => by positivity) (fun p hp0 hp m => ?_) hgrow
  have h := (S m).rate_le_one_sub_two_mul_add_sitePercRate (hn m) (hG m)
    (hrow m) (hcol m) hrc (hd m) (hd1 m) hp0 hp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- **Superlogarithmic-distance corollary of `StabCode.limsup_rate_le_one_sub_two_div_pred`**. -/
theorem limsup_rate_le_one_sub_two_div_pred_of_superlog {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.limsup (fun m => ((S m).numLogical : ℝ) / (Fintype.card (ιF m) : ℝ)) Filter.atTop ≤
      1 - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) := by
  refine limsup_rate_le_one_sub_two_div_pred S (fun m => lt_of_lt_of_le (by omega) (hn m))
    G hG d hrow hcol hrc hd hd1 fun ρ hρ0 hρ1 => ?_
  simpa using tendsto_card_pow_mul_pow_zero_of_superlog 1 hn hρ0 hρ1 hsuper

/-- **Zero-rate corollary at adjacency degree `(r - 1) * c = 3`** for general stabilizer codes. -/
theorem tendsto_rate_zero_of_adjDeg_three {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (hn : ∀ m, 0 < Fintype.card (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : (r - 1) * c = 3)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ((S m).numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
      Filter.atTop (nhds 0) := by
  have hls := limsup_rate_le_one_sub_two_div_pred S hn G hG d hrow hcol (by omega) hd hd1 hgrow
  have hzero : (1 : ℝ) - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) = 0 := by
    rw [hrc]; norm_num
  rw [hzero] at hls
  refine tendsto_zero_of_limsup_nonpos (fun m => by positivity) (fun m => ?_) hls
  have h1 : (S m).numLogical ≤ Fintype.card (ιF m) := by
    have := (S m).rank_add_numLogical; omega
  exact (div_le_one (Nat.cast_pos.2 (hn m))).2 (by exact_mod_cast h1)

end StabCode

/-! ### Part 3: General stabilizer KP Theorem 2 (exact `4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}`) -/

section DepolSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Pauli-support marginal of the i.i.d. depolarizing channel**:
summing `depolWeight p e` over all symplectic vectors `e : Symp ι F2` with `Symp.support e = Φ`
equals `faultWeight (fun _ => p) Φ` identically. -/
theorem sum_depolWeight_support_marginal (p : ℝ) (Φ : Finset ι) :
    ∑ e : Symp ι F2 with Symp.support e = Φ, depolWeight p e = faultWeight (fun _ => p) Φ := by
  have hsite : ∀ i : ι,
      (∑ c : F2 × F2 with ((c.1 ≠ 0 ∨ c.2 ≠ 0) ↔ i ∈ Φ), depolSite p c.1 c.2) =
        if i ∈ Φ then p else 1 - p := fun i => by
    have hF2 : ∀ x : F2, x = 0 ∨ x = 1 := fun x =>
      if hx : x = 0 then Or.inl hx else Or.inr (F2.eq_one_of_ne_zero hx)
    have h4 : ∀ f : F2 × F2 → ℝ,
        ∑ c : F2 × F2, f c = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := fun f => by
      rw [Fintype.sum_prod_type,
        Fintype.sum_eq_add (0 : F2) 1 zero_ne_one
          (fun x hx => absurd (F2.eq_one_of_ne_zero hx.1) hx.2),
        Fintype.sum_eq_add (0 : F2) 1 zero_ne_one
          (fun x hx => absurd (F2.eq_one_of_ne_zero hx.1) hx.2),
        Fintype.sum_eq_add (0 : F2) 1 zero_ne_one
          (fun x hx => absurd (F2.eq_one_of_ne_zero hx.1) hx.2)]
      ring
    rw [sum_filter, h4]
    by_cases hi : i ∈ Φ
    · simp [hi, depolSite]; ring
    · simp [hi, depolSite]
  have hprod : faultWeight (fun _ => p) Φ =
      ∏ i : ι,
        ∑ c : {c : F2 × F2 // c ∈ univ.filter (fun c : F2 × F2 => (c.1 ≠ 0 ∨ c.2 ≠ 0) ↔ i ∈ Φ)},
          depolSite p c.val.1 c.val.2 := by
    rw [faultWeight_eq_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [← hsite i, ← sum_coe_sort]
  conv_rhs => rw [hprod, Fintype.prod_sum]
  refine Finset.sum_bij (fun e he i => ⟨(Symp.x e i, Symp.z e i), ?_⟩) ?_ ?_ ?_ ?_
  · have hEq := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← hEq, Symp.mem_support]
    rfl
  · intro _ _; exact mem_univ _
  · intro e₁ _ e₂ _ h
    refine Symp.ext_xz (funext fun i => ?_) (funext fun i => ?_)
    · exact congrArg (fun z => z.val.1) (congrFun h i)
    · exact congrArg (fun z => z.val.2) (congrFun h i)
  · intro f _
    refine ⟨Symp.mk (fun i => (f i).val.1) (fun i => (f i).val.2),
      mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · ext i
      rw [Symp.mem_support]
      exact (mem_filter.mp (f i).property).2
    · funext i; exact Subtype.ext rfl
  · intro _ _; rfl

end DepolSupport

namespace StabCode

variable {ρ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symplectic syndrome of an error `e : Symp ι F2` with respect to checks `G : ρ → Symp ι F2`. -/
def stabSyn (G : ρ → Symp ι F2) (e : Symp ι F2) : ρ → F2 :=
  fun k => Symp.form (G k) e

/-- A general stabilizer syndrome decoder `dec : (ρ → F2) → Symp ι F2` is consistent if it
reproduces every valid symplectic syndrome `stabSyn G e`. -/
def IsConsistentSyn (G : ρ → Symp ι F2) (dec : (ρ → F2) → Symp ι F2) : Prop :=
  ∀ e : Symp ι F2, stabSyn G (dec (stabSyn G e)) = stabSyn G e

/-- A general stabilizer syndrome decoder is minimum-Pauli-weight if it is consistent and returns a
vector of least Pauli weight among all vectors with the same symplectic syndrome. -/
def IsMinWeightSyn (G : ρ → Symp ι F2) (dec : (ρ → F2) → Symp ι F2) : Prop :=
  IsConsistentSyn G dec ∧
    ∀ e c : Symp ι F2, stabSyn G c = stabSyn G e → Symp.weight (dec (stabSyn G e)) ≤ Symp.weight c

/-- A general stabilizer syndrome decoder is Pauli-cluster-halving if it is consistent and on every
isolated cluster `C` of `Symp.support (e + dec (stabSyn G e))` in `stabAdjGraph G`, at least half
the qubits of `C` lie in `Symp.support e`. -/
def IsClusterHalvingSyn (G : ρ → Symp ι F2) (dec : (ρ → F2) → Symp ι F2) : Prop :=
  IsConsistentSyn G dec ∧
    ∀ e : Symp ι F2, ∀ C : Finset ι,
      C ⊆ Symp.support (e + dec (stabSyn G e)) →
      (∀ u ∈ C, ∀ v ∈ Symp.support (e + dec (stabSyn G e)) \ C, ¬ (stabAdjGraph G).Adj u v) →
      C.card ≤ 2 * (C ∩ Symp.support e).card

/-- Canonical minimum-Pauli-weight syndrome decoder for general stabilizer checks `G`. -/
noncomputable def minWeightSynDecoder (G : ρ → Symp ι F2) : (ρ → F2) → Symp ι F2 := fun s =>
  open Classical in
  if hs : ∃ c : Symp ι F2, stabSyn G c = s then
    Function.argminOn Symp.weight {c : Symp ι F2 | stabSyn G c = s} hs
  else
    0

theorem isMinWeightSyn_minWeightSynDecoder (G : ρ → Symp ι F2) :
    IsMinWeightSyn G (minWeightSynDecoder G) := by
  classical
  constructor
  · intro e
    have hs : ∃ c : Symp ι F2, stabSyn G c = stabSyn G e := ⟨e, rfl⟩
    unfold minWeightSynDecoder
    simp only [hs, ↓reduceDIte]
    exact Function.argminOn_mem Symp.weight {c : Symp ι F2 | stabSyn G c = stabSyn G e} hs
  · intro e c hc
    have hs : ∃ c' : Symp ι F2, stabSyn G c' = stabSyn G e := ⟨e, rfl⟩
    unfold minWeightSynDecoder
    simp only [hs, ↓reduceDIte]
    exact Function.argminOn_le Symp.weight (s := {c' : Symp ι F2 | stabSyn G c' = stabSyn G e}) hc

/-- **Every minimum-Pauli-weight stabilizer decoder is Pauli-cluster-halving**. -/
theorem IsMinWeightSyn.isClusterHalvingSyn {G : ρ → Symp ι F2} {dec : (ρ → F2) → Symp ι F2}
    (hmin : IsMinWeightSyn G dec) : IsClusterHalvingSyn G dec := by
  refine ⟨hmin.1, fun e C hC hiso => ?_⟩
  set c : Symp ι F2 := dec (stabSyn G e)
  have hsyn_ec : ∀ k : ρ, Symp.form (G k) (e + c) = 0 := fun k => by
    have hk : Symp.form (G k) c = Symp.form (G k) e := congrFun (hmin.1 e) k
    rw [map_add, hk]
    exact F2.add_self _
  have hsyn_restr : stabSyn G (c + Symp.restrict (C : Set ι) (e + c)) = stabSyn G e := by
    funext k
    change Symp.form (G k) (c + Symp.restrict (C : Set ι) (e + c)) = Symp.form (G k) e
    rw [map_add, symp_form_restrict_eq_zero_of_isolated G hiso k (hsyn_ec k), add_zero]
    exact congrFun (hmin.1 e) k
  have hle : Symp.weight c ≤ Symp.weight (c + Symp.restrict (C : Set ι) (e + c)) :=
    hmin.2 e _ hsyn_restr
  have hswap := symp_weight_swap hC
  omega

open scoped Classical in
/-- **General stabilizer maximum-likelihood (ML) decoder predicate** for Pauli weights
`w : Symp ι F2 → ℝ`. -/
def IsMLSyn (S : StabCode ι) (G : ρ → Symp ι F2) (w : Symp ι F2 → ℝ)
    (dec : (ρ → F2) → Symp ι F2) : Prop :=
  IsConsistentSyn G dec ∧
    ∀ (s : ρ → F2) (c : Symp ι F2), stabSyn G c = s →
      ∑ e : Symp ι F2 with stabSyn G e = s ∧ e + c ∈ S.hat, w e ≤
        ∑ e : Symp ι F2 with stabSyn G e = s ∧ e + dec s ∈ S.hat, w e

/-- Canonical general stabilizer ML syndrome decoder under Pauli weights `w`. -/
noncomputable def mlSynDecoder (S : StabCode ι) (G : ρ → Symp ι F2) (w : Symp ι F2 → ℝ) :
    (ρ → F2) → Symp ι F2 := fun s =>
  open Classical in
  if hs : (univ.filter fun c : Symp ι F2 => stabSyn G c = s).Nonempty then
    Classical.choose <|
      Finset.exists_max_image (univ.filter fun c : Symp ι F2 => stabSyn G c = s)
        (fun c => ∑ e : Symp ι F2 with stabSyn G e = s ∧ e + c ∈ S.hat, w e) hs
  else
    0

theorem isMLSyn_mlSynDecoder (S : StabCode ι) (G : ρ → Symp ι F2) (w : Symp ι F2 → ℝ) :
    S.IsMLSyn G w (S.mlSynDecoder G w) := by
  classical
  constructor
  · intro e
    have hs : (univ.filter fun c : Symp ι F2 => stabSyn G c = stabSyn G e).Nonempty :=
      ⟨e, mem_filter.mpr ⟨mem_univ e, rfl⟩⟩
    unfold mlSynDecoder
    simp only [hs, ↓reduceDIte]
    exact (mem_filter.mp (Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c : Symp ι F2 => stabSyn G c = stabSyn G e)
        (fun c => ∑ e' : Symp ι F2 with stabSyn G e' = stabSyn G e ∧ e' + c ∈ S.hat, w e')
        hs)).1).2
  · intro s c hc
    have hs : (univ.filter fun c' : Symp ι F2 => stabSyn G c' = s).Nonempty :=
      ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩
    unfold mlSynDecoder
    simp only [hs, ↓reduceDIte]
    exact (Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c' : Symp ι F2 => stabSyn G c' = s)
        (fun c' => ∑ e' : Symp ι F2 with stabSyn G e' = s ∧ e' + c' ∈ S.hat, w e') hs)).2
      c (mem_filter.mpr ⟨mem_univ c, hc⟩)

open scoped Classical in
/-- **General stabilizer ML optimality**: under any Pauli weight `w`, any ML syndrome decoder
`dec` has logical failure weight at most that of every consistent decoder `dec'`. -/
theorem IsMLSyn.prob_fail_le [Finite ρ] {S : StabCode ι} {G : ρ → Symp ι F2}
    {w : Symp ι F2 → ℝ} {dec dec' : (ρ → F2) → Symp ι F2}
    (hml : S.IsMLSyn G w dec) (hcons : IsConsistentSyn G dec') :
    ∑ e : Symp ι F2 with e + dec (stabSyn G e) ∉ S.hat, w e ≤
      ∑ e : Symp ι F2 with e + dec' (stabSyn G e) ∉ S.hat, w e := by
  have h := sum_filter_not_le_of_sum_fiber_le (stabSyn G) w (fun e c => e + c ∈ S.hat) dec dec'
    fun e => by convert hml.2 _ _ (hcons e)
  convert h

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 2 for general (non-CSS) `(r, c)`-LDPC stabilizer codes
(cluster-halving / minimum-Pauli-weight form)**:
under i.i.d. single-qubit depolarizing noise `depolWeight p` (`0 ≤ p ≤ 1 / 2`) below the exact
printed threshold `4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}` (`z = (r - 1) c ≥ 3`,
`p₀ = (z - 1)⁻¹`, equivalently `kpPauliRate ((r - 1) * c) p < 1`), every Pauli-cluster-halving
(in particular minimum-Pauli-weight) decoder fails logically with probability at most
`|ι| / ((z - 2) (1 - kpPauliRate z p)) * kpPauliRate z p ^ d`. -/
theorem IsClusterHalvingSyn.prob_depolFail_le_of_ldpc_kp [Fintype ρ] (S : StabCode ι)
    {G : ρ → Symp ι F2} (hG : Submodule.span F2 (Set.range G) = S.hat)
    {dec : (ρ → F2) → Symp ι F2} (hdec : IsClusterHalvingSyn G dec) {r c d : ℕ}
    (hrow : ∀ k : ρ, Symp.weight (G k) ≤ r)
    (hcol : ∀ i : ι, (univ.filter fun k : ρ => i ∈ Symp.support (G k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : S.DistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1) :
    ∑ e : Symp ι F2 with e + dec (stabSyn G e) ∉ S.hat, depolWeight p e ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) p)) *
        kpPauliRate ((r - 1) * c) p ^ d := by
  have hp1 : p ≤ 1 := by linarith
  have hsub : (univ.filter fun e : Symp ι F2 => e + dec (stabSyn G e) ∉ S.hat) ⊆
      univ.filter fun e : Symp ι F2 =>
        d ≤ (stabAdjGraph G).maxConnAlpha (1 / 2) (Symp.support e) := by
    intro e he
    have hfail : e + dec (stabSyn G e) ∉ S.hat := (mem_filter.mp he).2
    have hdual : e + dec (stabSyn G e) ∈ Symp.dual S.hat := by
      rw [Symp.mem_dual]
      intro v hv
      rw [← hG] at hv
      refine Submodule.span_induction
        (p := fun w _ => Symp.form w (e + dec (stabSyn G e)) = 0)
        (fun w hw => ?_) (by simp)
        (fun a b _ _ ha hb => by
          rw [LinearMap.map_add Symp.form a b, LinearMap.add_apply, ha, hb, add_zero])
        (fun r a _ ha => by
          rw [LinearMap.map_smul Symp.form r a, LinearMap.smul_apply, ha, smul_zero]) hv
      obtain ⟨k, rfl⟩ := hw
      have hk : Symp.form (G k) (dec (stabSyn G e)) = Symp.form (G k) e := congrFun (hdec.1 e) k
      rw [map_add, hk]
      exact F2.add_self _
    obtain ⟨C, hCe, hCconn, hiso, hCdual, hCnot⟩ :=
      S.exists_connected_logical_component hG hdual hfail
    have hdC : d ≤ C.card := by
      by_contra hlt
      push Not at hlt
      have hw : Symp.weight (Symp.restrict (C : Set ι) (e + dec (stabSyn G e))) = C.card := by
        rw [Symp.weight, Symp.support_restrict]
        have hEq : (Symp.support (e + dec (stabSyn G e))).filter (· ∈ (C : Set ι)) = C := by
          ext i; simp only [mem_filter, SetLike.mem_coe]
          exact ⟨fun h => h.2, fun h => ⟨hCe h, h⟩⟩
        rw [hEq]
      exact hCnot ((distGE_iff_symp.1 hd) _ hCdual (by omega))
    have hhalf := hdec.2 e C hCe hiso
    have halpha : IsAlphaSubset (1 / 2 : ℝ) (Symp.support e) C := by
      unfold IsAlphaSubset
      have hreal : (C.card : ℝ) ≤ 2 * ((C ∩ Symp.support e).card : ℝ) := by exact_mod_cast hhalf
      linarith
    exact mem_filter.mpr ⟨mem_univ e,
      ((stabAdjGraph G).le_maxConnAlpha_iff (1 / 2) (Symp.support e) hd1).mpr
        ⟨C, hdC, hCconn, halpha⟩⟩
  have hlift :
      (∑ e : Symp ι F2 with d ≤ (stabAdjGraph G).maxConnAlpha (1 / 2) (Symp.support e),
          depolWeight p e) =
        ∑ Φ : Finset ι with d ≤ (stabAdjGraph G).maxConnAlpha (1 / 2) Φ,
          faultWeight (fun _ => p) Φ := by
    rw [← sum_fiberwise_of_maps_to (g := Symp.support)
      (t := univ.filter fun Φ : Finset ι => d ≤ (stabAdjGraph G).maxConnAlpha (1 / 2) Φ)
      (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)]
    refine sum_congr rfl fun Φ hΦ => ?_
    have hfilt : (univ.filter fun e : Symp ι F2 =>
          d ≤ (stabAdjGraph G).maxConnAlpha (1 / 2) (Symp.support e)).filter
          (fun e => Symp.support e = Φ) =
        univ.filter fun e : Symp ι F2 => Symp.support e = Φ := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.mp hΦ).2, h⟩⟩
    rw [hfilt]
    exact sum_depolWeight_support_marginal p Φ
  have hr' : SimpleGraph.fglK ((r - 1) * c) * iidAlphaRate (1 / 2) p < 1 := by
    rwa [← kpPauliRate_eq_fglK_mul_iidAlphaRate ((r - 1) * c) hp0 hp1]
  calc ∑ e : Symp ι F2 with e + dec (stabSyn G e) ∉ S.hat, depolWeight p e
      ≤ ∑ e : Symp ι F2 with d ≤ (stabAdjGraph G).maxConnAlpha (1 / 2) (Symp.support e),
          depolWeight p e :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => depolWeight_nonneg hp0 hp1 e
    _ = ∑ Φ : Finset ι with d ≤ (stabAdjGraph G).maxConnAlpha (1 / 2) Φ,
          faultWeight (fun _ => p) Φ := hlift
    _ ≤ (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) *
            (1 - SimpleGraph.fglK ((r - 1) * c) * iidAlphaRate (1 / 2) p)) *
          (SimpleGraph.fglK ((r - 1) * c) * iidAlphaRate (1 / 2) p) ^ d :=
        (stabAdjGraph G).prob_maxConnAlpha_ge_le_iid hrc (degree_stabAdjGraph_le G hrow hcol)
          hd1 (by norm_num) (by norm_num) hp0 hp2 hr'
    _ = (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) p)) *
        kpPauliRate ((r - 1) * c) p ^ d := by
        rw [← kpPauliRate_eq_fglK_mul_iidAlphaRate ((r - 1) * c) hp0 hp1]

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 2 for general (non-CSS) `(r, c)`-LDPC stabilizer codes
(full symplectic maximum-likelihood decoding)**:
under i.i.d. depolarizing noise `depolWeight p` (`0 ≤ p ≤ 1 / 2`,
`4 p (1 - p) < p₀² (1 - p₀)^{2(z - 2)}`), every symplectic ML decoder has logical failure
probability at most `|ι| / ((z - 2) (1 - kpPauliRate z p)) * kpPauliRate z p ^ d`. -/
theorem IsMLSyn.prob_depolFail_le_of_ldpc_kp [Fintype ρ] {S : StabCode ι}
    {G : ρ → Symp ι F2} (hG : Submodule.span F2 (Set.range G) = S.hat)
    {dec : (ρ → F2) → Symp ι F2} {r c d : ℕ}
    (hrow : ∀ k : ρ, Symp.weight (G k) ≤ r)
    (hcol : ∀ i : ι, (univ.filter fun k : ρ => i ∈ Symp.support (G k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : S.DistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1)
    (hml : S.IsMLSyn G (depolWeight p) dec) :
    ∑ e : Symp ι F2 with e + dec (stabSyn G e) ∉ S.hat, depolWeight p e ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) p)) *
        kpPauliRate ((r - 1) * c) p ^ d :=
  (hml.prob_fail_le (isMinWeightSyn_minWeightSynDecoder G).1).trans
    ((isMinWeightSyn_minWeightSynDecoder G).isClusterHalvingSyn.prob_depolFail_le_of_ldpc_kp
      S hG hrow hcol hrc hd hd1 hp0 hp2 hr)

open scoped Classical in
/-- **Asymptotic Kovalev–Pryadko Theorem 2 for general (non-CSS) `(r, c)`-LDPC stabilizer families**
with `|ι m| * ρ ^ (d m) → 0` for all `ρ ∈ [0, 1)`. -/
theorem tendsto_depolMLFail_zero_of_ldpc_kp {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1)
    (dec : ∀ m, (ρF m → F2) → Symp (ιF m) F2)
    (hml : ∀ m, (S m).IsMLSyn (G m) (depolWeight p) (dec m))
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m => ∑ e : Symp (ιF m) F2 with e + dec m (stabSyn (G m) e) ∉ (S m).hat,
          depolWeight p e)
      Filter.atTop (nhds 0) := by
  let ρ : ℝ := kpPauliRate ((r - 1) * c) p
  let K : ℝ := 1 / ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - ρ))
  have hρ0 : 0 ≤ ρ := kpPauliRate_nonneg hrc p
  have hupper : Filter.Tendsto (fun m => K * ((Fintype.card (ιF m) : ℝ) * ρ ^ d m))
      Filter.atTop (nhds 0) := by
    simpa using (hgrow ρ hρ0 hr).const_mul K
  refine squeeze_zero (fun m => sum_nonneg fun e _ => depolWeight_nonneg hp0 (by linarith) e)
    (fun m => ?_) hupper
  have h := (hml m).prob_depolFail_le_of_ldpc_kp (hG m) (hrow m) (hcol m) hrc (hd m) (hd1 m)
    hp0 hp2 hr
  simpa only [K, ρ, one_div, one_mul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

open scoped Classical in
/-- **Superlogarithmic-distance Kovalev–Pryadko Theorem 2 for general (non-CSS) `(r, c)`-LDPC
stabilizer families** (covering every power-law distance `d_m ≥ c n_m^α`). -/
theorem tendsto_depolMLFail_zero_of_superlog_kp {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1)
    (dec : ∀ m, (ρF m → F2) → Symp (ιF m) F2)
    (hml : ∀ m, (S m).IsMLSyn (G m) (depolWeight p) (dec m))
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ e : Symp (ιF m) F2 with e + dec m (stabSyn (G m) e) ∉ (S m).hat,
          depolWeight p e)
      Filter.atTop (nhds 0) := by
  refine tendsto_depolMLFail_zero_of_ldpc_kp S G hG d hrow hcol hrc hd hd1 hp0 hp2 hr dec hml
    fun ρ hρ0 hρ1 => ?_
  simpa using tendsto_card_pow_mul_pow_zero_of_superlog 1 hn hρ0 hρ1 hsuper

end StabCode
