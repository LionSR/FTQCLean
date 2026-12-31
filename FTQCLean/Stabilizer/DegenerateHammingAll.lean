/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds
import FTQCLean.Stabilizer.DegenerateHammingTwo
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nemec–Tansuwannont degenerate quantum Hamming bounds for all lengths

Nemec and Tansuwannont (*A Hamming-Like Bound for Degenerate Stabilizer Codes*, arXiv:2306.00048)
establish a Hamming-like upper bound for degenerate `[[n, k, 2t + 1]]` stabilizer codes:

> **Corollary 1.** There exists an `N(t) ∈ ℕ` such that for all `n ≥ N(t)`, any degenerate
> `[[n, k, 2t + 1]]` stabilizer code satisfies
> `2 ^ (k + 1) * ∑_{i=0}^{t} 3 ^ i * (n - 2t choose i) ≤ 2 ^ n`.   (18)

> **Corollary 2.** Every degenerate `[[n, k, 3]]` stabilizer code satisfies eq. (18) at `t = 1`
> (`2 ^ (k + 1) * (1 + 3 * (n - 2)) ≤ 2 ^ n`).

Their Table I gives `N(2) = 60`, and their conclusion asks whether Corollary 1 holds for all `n`
for `t > 1`. `FTQCLean/Stabilizer/DegenerateHammingTwo.lean` proves eq. (18) at `t = 2` for every
`n ≤ 59` (`StabCode.degenerate_hamming_two_of_card_le_59`).

This file proves the disjoint-stabilizer syndrome-counting bound for every `t` and every `n`, and
derives:

* `StabCode.exists_disjoint_degenerate_hamming`: for every degenerate `[[n, k, 2t + 1]]` stabilizer
  code, there exist `m ≥ 1` and `w ≤ min n (2 t m)` such that
  `2 ^ (k + m) * ∑_{i ≤ t} 3 ^ i * (n - w choose i) ≤ 2 ^ n`.
* `StabCode.degenerate_hamming_asymptotic`: Nemec–Tansuwannont Corollary 1 for every `t ≥ 1`
  (`∃ N, ∀ n ≥ N, ...`), proved analytically by Bernoulli's inequality on binomial ratios and
  step-`2t` induction.
* `StabCode.degenerate_hamming_two_of_card_ge_57`: Nemec–Tansuwannont Corollary 1 at `t = 2` for
  every `n ≥ 57` (improving `N(2) = 60` to `57`).
* `StabCode.degenerate_hamming_two`: **Nemec–Tansuwannont Corollary 1 at `t = 2` for every
  `n : ℕ`**, combining `StabCode.degenerate_hamming_two_of_card_le_59` (`n ≤ 59`) and
  `StabCode.degenerate_hamming_two_of_card_ge_57` (`n ≥ 57`).
* `StabCode.degenerate_hamming_one_of_card_ge_11` and `StabCode.degenerate_hamming_one`:
  **Nemec–Tansuwannont Corollary 2** (`t = 1`, `d = 3`) for every `n : ℕ` (combining `n ≥ 11` from
  the disjoint-stabilizer bound, `n ≤ 4` from `StabCode.rains_odd`, and six explicit integer
  shadow-LP certificates for `5 ≤ n ≤ 10`).
-/

open Finset

namespace StabCode

/-! ### Disjoint-stabilizer syndrome counting -/

section EmbedCompl

variable {ι : Type*} [DecidableEq ι]

/-- Extension by zero from the complement of `W : Finset ι` to `Symp ι F2`. -/
private def embedCompl (W : Finset ι) :
    Symp {i : ι // i ∉ W} F2 →ₗ[F2] Symp ι F2 where
  toFun e := Symp.mk (fun i => if hi : i ∉ W then e (Sum.inl ⟨i, hi⟩) else 0)
    (fun i => if hi : i ∉ W then e (Sum.inr ⟨i, hi⟩) else 0)
  map_add' e₁ e₂ := by
    apply Symp.ext_xz <;> funext i <;> by_cases hi : i ∈ W <;> simp [hi]
  map_smul' c e := by
    apply Symp.ext_xz <;> funext i <;> by_cases hi : i ∈ W <;> simp [hi]

private theorem embedCompl_injective (W : Finset ι) :
    Function.Injective (embedCompl W) := by
  intro e₁ e₂ h
  apply Symp.ext_xz <;> funext ⟨i, hi⟩
  · have h1 := congrFun h (Sum.inl i)
    simpa [embedCompl, Symp.mk_inl, hi] using h1
  · have h2 := congrFun h (Sum.inr i)
    simpa [embedCompl, Symp.mk_inr, hi] using h2

end EmbedCompl

section DisjointPacking

variable {ι : Type*} [Fintype ι]

/-- Single-qubit symplectic probe supported on one site of `g ≠ 0` that anticommutes with `g`. -/
private noncomputable def probeVec [DecidableEq ι] (g : Symp ι F2) : Symp ι F2 :=
  if h : (Symp.support g).Nonempty then
    let q := h.choose
    if g (Sum.inl q) ≠ 0 then Symp.mk 0 (Pi.single q 1) else Symp.mk (Pi.single q 1) 0
  else 0

private theorem probeVec_mem_supported [DecidableEq ι] {g : Symp ι F2} (hg : g ≠ 0) :
    probeVec g ∈ Symp.supported (Symp.support g : Set ι) := by
  have hne : (Symp.support g).Nonempty := Finset.ne_empty_iff_nonempty.1 (by simpa using hg)
  have hq : hne.choose ∈ Symp.support g := hne.choose_spec
  rw [Symp.mem_supported]
  intro i hi
  have hneq : i ≠ hne.choose := fun h => hi (h ▸ hq)
  simp only [probeVec, dite_eq_left, hne]
  split_ifs <;> simp [Symp.mk_inl, Symp.mk_inr, Pi.single_eq_of_ne hneq]

private theorem form_probeVec_self [DecidableEq ι] {g : Symp ι F2} (hg : g ≠ 0) :
    Symp.form (probeVec g) g = 1 := by
  have hne : (Symp.support g).Nonempty := Finset.ne_empty_iff_nonempty.1 (by simpa using hg)
  have hq : hne.choose ∈ Symp.support g := hne.choose_spec
  simp only [probeVec, dite_eq_left, hne]
  split_ifs with hx
  · rw [Symp.form_apply]
    have hx1 : g (Sum.inl hne.choose) = 1 := by
      have : ∀ c : F2, c ≠ 0 → c = 1 := by decide
      exact this _ hx
    simp [Symp.x_apply, dotProduct, Pi.single_apply, hx1]
  · push Not at hx
    have hz : g (Sum.inr hne.choose) ≠ 0 := by
      rcases Symp.mem_support.1 hq with h | h
      · exact (h hx).elim
      · exact h
    have hz1 : g (Sum.inr hne.choose) = 1 := by
      have : ∀ c : F2, c ≠ 0 → c = 1 := by decide
      exact this _ hz
    rw [Symp.form_apply, Symp.x_mk, Symp.z_mk]
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub,
      Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      Symp.z_apply, hz1]
    decide

private theorem form_probeVec_of_disjoint [DecidableEq ι] {g h : Symp ι F2} (hg : g ≠ 0)
    (hdisj : Disjoint (Symp.support g) (Symp.support h)) :
    Symp.form (probeVec g) h = 0 := by
  refine Symp.form_eq_zero_of_disjoint (s := (Symp.support g : Set ι))
    (t := (Symp.support h : Set ι)) (Finset.disjoint_coe.2 hdisj) (probeVec_mem_supported hg) ?_
  exact Symp.mem_supported_iff.2 Subset.rfl

private theorem disjoint_support_embedCompl [DecidableEq ι] (W : Finset ι)
    (e : Symp {i : ι // i ∉ W} F2) :
    Disjoint (Symp.support (embedCompl W e)) W := by
  rw [Finset.disjoint_left]
  intro i hi hiW
  rw [Symp.mem_support] at hi
  have hni : ¬ i ∉ W := not_not.2 hiW
  simp [embedCompl, Symp.mk_inl, Symp.mk_inr, hni] at hi

private theorem weight_embedCompl [DecidableEq ι] (W : Finset ι)
    (e : Symp {i : ι // i ∉ W} F2) :
    Symp.weight (embedCompl W e) = Symp.weight e := by
  have hsupp : Symp.support (embedCompl W e) =
      (Symp.support e).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext i
    simp only [Symp.mem_support, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    constructor
    · intro h
      by_cases hi : i ∉ W
      · refine ⟨i, hi, ?_, rfl⟩
        simpa [embedCompl, Symp.mk_inl, Symp.mk_inr, hi] using h
      · simp [embedCompl, Symp.mk_inl, Symp.mk_inr, hi] at h
    · rintro ⟨j, hj, hmem, rfl⟩
      simpa [embedCompl, Symp.mk_inl, Symp.mk_inr, hj] using hmem
  rw [Symp.weight, hsupp, Finset.card_map, Symp.weight]

/-- **Disjoint-stabilizer degenerate quantum Hamming bound** (cf. Nemec–Tansuwannont,
arXiv:2306.00048, §III): for every degenerate `[[n, k, 2t + 1]]` stabilizer code `S`, taking a
maximal pairwise support-disjoint family `G` of `m ≥ 1` nonidentity stabilizers of weight at most
`2t` yields `w = |⋃_{g ∈ G} supp(g)| ≤ min n (2t m)` such that
`2 ^ (k + m) * ∑_{i ≤ t} 3 ^ i * (n - w choose i) ≤ 2 ^ n`. -/
theorem exists_disjoint_degenerate_hamming {S : StabCode ι} {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (hdeg : S.IsDegenerateFor t) :
    ∃ m ≥ 1, ∃ w ≤ min (Fintype.card ι) (2 * t * m),
      2 ^ (S.numLogical + m) *
        (∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - w).choose i) ≤
        2 ^ Fintype.card ι := by
  classical
  -- Step 1: pick a maximal pairwise support-disjoint family of low-weight stabilizers in `S.hat`.
  obtain ⟨P₀, hP₀S, hP₀1, hP₀w⟩ := hdeg
  have hg₀_mem : P₀.toSymp ∈ S.hat := S.mem_hat.2 ⟨P₀, hP₀S, rfl⟩
  have hg₀_ne : P₀.toSymp ≠ 0 := fun h => hP₀1 (S.eq_one_of_toSymp_eq_zero hP₀S h)
  have hg₀_w : Symp.weight P₀.toSymp ≤ 2 * t := by simpa [GenPauli.weight_def] using hP₀w
  let IsValid : Finset (Symp ι F2) → Prop := fun G =>
    G.Nonempty ∧
    (∀ g ∈ G, g ∈ S.hat ∧ g ≠ 0 ∧ Symp.weight g ≤ 2 * t) ∧
    (G : Set (Symp ι F2)).Pairwise (fun a b => Disjoint (Symp.support a) (Symp.support b))
  let C : Finset (Finset (Symp ι F2)) := Finset.univ.filter IsValid
  have hC_ne : C.Nonempty := by
    refine ⟨{P₀.toSymp}, Finset.mem_filter.2
      ⟨Finset.mem_univ _, Finset.singleton_nonempty _, ?_, ?_⟩⟩
    · intro g hg
      rw [Finset.mem_singleton.1 hg]
      exact ⟨hg₀_mem, hg₀_ne, hg₀_w⟩
    · simp
  obtain ⟨G, hGC, hGmax⟩ := Finset.exists_max_image C Finset.card hC_ne
  obtain ⟨hGne, hGmem, hGpair⟩ := (Finset.mem_filter.1 hGC).2
  set W : Finset ι := G.biUnion Symp.support
  -- Step 2: maximality implies no nonzero element of `S.hat` of weight `≤ 2t` is disjoint from `W`.
  have hmax : ∀ h ∈ S.hat, Symp.weight h ≤ 2 * t → Disjoint (Symp.support h) W → h = 0 := by
    intro h hh hw hdisj
    by_contra hne
    have hhnotG : h ∉ G := by
      intro hmem
      have hsub : Symp.support h ⊆ W := Finset.subset_biUnion_of_mem Symp.support hmem
      have hemp : Symp.support h = ∅ :=
        disjoint_self.1 (Finset.disjoint_of_subset_right hsub hdisj)
      exact hne (Symp.support_eq_empty.1 hemp)
    have hvalid : insert h G ∈ C := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.insert_nonempty h G, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.1 hg with rfl | hgG
        · exact ⟨hh, hne, hw⟩
        · exact hGmem g hgG
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hGpair, fun a ha _ => ?_⟩
        have hd1 := Finset.disjoint_of_subset_right
          (Finset.subset_biUnion_of_mem Symp.support ha) hdisj
        exact ⟨hd1, hd1.symm⟩
    have hle := hGmax (insert h G) hvalid
    rw [Finset.card_insert_of_notMem hhnotG] at hle
    omega
  -- Step 3: inject `G.powerset × {e on Wᶜ : wt e ≤ t}` into the dual `S.hat →ₗ[F2] F2`.
  let syn : Symp ι F2 →ₗ[F2] (S.hat →ₗ[F2] F2) :=
    { toFun := fun v =>
        { toFun := fun g => Symp.form v g.val
          map_add' := fun g₁ g₂ => map_add (Symp.form v) g₁.val g₂.val
          map_smul' := fun c g => by
            change Symp.form v (c • g.val) = c * Symp.form v g.val
            rw [map_smul, smul_eq_mul] }
      map_add' := fun v₁ v₂ => by
        ext g
        change Symp.form (v₁ + v₂) g.val = Symp.form v₁ g.val + Symp.form v₂ g.val
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c v => by
        ext g
        change Symp.form (c • v) g.val = c * Symp.form v g.val
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  let Domain := {A : Finset (Symp ι F2) // A ⊆ G} ×
    {e : Symp {i : ι // i ∉ W} F2 // Symp.weight e < t + 1}
  let φ : Domain → (S.hat →ₗ[F2] F2) := fun p =>
    syn ((∑ g ∈ p.1.val, probeVec g) + embedCompl W p.2.val)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨A, hAG⟩, ⟨e₁, he₁⟩⟩ ⟨⟨B, hBG⟩, ⟨e₂, he₂⟩⟩ hEq
    have hsub0 : syn (((∑ g ∈ A, probeVec g) - (∑ g ∈ B, probeVec g)) +
        embedCompl W (e₁ - e₂)) = 0 := by
      have h1 : syn ((∑ g ∈ A, probeVec g) + embedCompl W e₁) -
          syn ((∑ g ∈ B, probeVec g) + embedCompl W e₂) = 0 := sub_eq_zero.2 hEq
      rw [← map_sub] at h1
      convert h1 using 2
      rw [map_sub]
      abel
    have hdual : ((∑ g ∈ A, probeVec g) - (∑ g ∈ B, probeVec g)) +
        embedCompl W (e₁ - e₂) ∈ Symp.dual S.hat := by
      rw [Symp.mem_dual']
      intro g hg
      have := congrArg (fun f : S.hat →ₗ[F2] F2 => f ⟨g, hg⟩) hsub0
      simpa [syn] using this
    -- Extract `A = B` by pairing with every `h ∈ G`.
    have hAB : A = B := by
      ext h
      by_cases hhG : h ∈ G
      · have hhS : h ∈ S.hat := (hGmem h hhG).1
        have hzero : Symp.form (((∑ g ∈ A, probeVec g) - (∑ g ∈ B, probeVec g)) +
            embedCompl W (e₁ - e₂)) h = 0 := Symp.mem_dual'.1 hdual h hhS
        have hem : Symp.form (embedCompl W (e₁ - e₂)) h = 0 := by
          refine Symp.form_eq_zero_of_disjoint
            (Finset.disjoint_coe.2 (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem Symp.support hhG)
              (disjoint_support_embedCompl W (e₁ - e₂))))
            (Symp.mem_supported_iff.2 Subset.rfl) (Symp.mem_supported_iff.2 Subset.rfl)
        have hsum_eval : ∀ S' : Finset (Symp ι F2), S' ⊆ G →
            Symp.form (∑ g ∈ S', probeVec g) h = if h ∈ S' then 1 else 0 := by
          intro S' hS'G
          rw [map_sum, LinearMap.sum_apply]
          calc ∑ g ∈ S', Symp.form (probeVec g) h
              = ∑ g ∈ S', if g = h then (1 : F2) else 0 := by
                refine Finset.sum_congr rfl fun g hgS' => ?_
                by_cases hgh : g = h
                · subst hgh; simp [form_probeVec_self (hGmem g hhG).2.1]
                · simp [hgh, form_probeVec_of_disjoint (hGmem g (hS'G hgS')).2.1
                    (hGpair (hS'G hgS') hhG hgh)]
            _ = if h ∈ S' then 1 else 0 := by simp
        rw [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hem, add_zero,
          hsum_eval A hAG, hsum_eval B hBG] at hzero
        by_cases hA : h ∈ A <;> by_cases hB : h ∈ B <;> simp [hA, hB] at hzero ⊢
      · exact ⟨fun hA => (hhG (hAG hA)).elim, fun hB => (hhG (hBG hB)).elim⟩
    subst hAB
    -- Now `embedCompl W (e₁ - e₂) ∈ Symp.dual S.hat` has weight `≤ 2t`, hence is `0`.
    rw [sub_self, zero_add] at hdual
    have hw_diff : Symp.weight (embedCompl W (e₁ - e₂)) ≤ 2 * t := by
      rw [weight_embedCompl]
      calc Symp.weight (e₁ - e₂) = Symp.weight (e₁ + -e₂) := by rw [sub_eq_add_neg]
        _ ≤ Symp.weight e₁ + Symp.weight (-e₂) := Symp.weight_add_le _ _
        _ = Symp.weight e₁ + Symp.weight e₂ := by rw [Symp.weight_neg]
        _ ≤ t + t := Nat.add_le_add (Nat.lt_succ_iff.1 he₁) (Nat.lt_succ_iff.1 he₂)
        _ = 2 * t := by omega
    have hmemS : embedCompl W (e₁ - e₂) ∈ S.hat :=
      (distGE_iff_symp.1 hd) _ hdual (Nat.lt_succ_of_le hw_diff)
    have h0 : embedCompl W (e₁ - e₂) = 0 :=
      hmax _ hmemS hw_diff (disjoint_support_embedCompl W (e₁ - e₂))
    have he12 : e₁ = e₂ := sub_eq_zero.1 (embedCompl_injective W (by simpa using h0))
    subst he12
    rfl
  -- Step 4: count `Domain` vs `S.hat →ₗ[F2] F2`.
  have : Finite (S.hat →ₗ[F2] F2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (S.hat →ₗ[F2] F2) := Fintype.ofFinite _
  have hcard_le : Nat.card Domain ≤ Nat.card (S.hat →ₗ[F2] F2) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective φ hφ_inj
  have hcard_dual : Nat.card (S.hat →ₗ[F2] F2) = 2 ^ S.rank := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2), ZMod.card,
      Subspace.dual_finrank_eq, StabCode.rank]
  have hcard_powerset : Nat.card {A : Finset (Symp ι F2) // A ⊆ G} = 2 ^ G.card := by
    rw [Nat.card_eq_fintype_card]
    have e : {A : Finset (Symp ι F2) // A ⊆ G} ≃ {A // A ∈ G.powerset} :=
      Equiv.subtypeEquivRight fun _ => Finset.mem_powerset.symm
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powerset]
  have hcard_compl : Fintype.card {i : ι // i ∉ W} = Fintype.card ι - W.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcard_ball :
      Nat.card {e : Symp {i : ι // i ∉ W} F2 // Symp.weight e < t + 1} =
        ∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - W.card).choose i := by
    rw [Symp.card_weight_lt, hcard_compl]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcard_dom : Nat.card Domain =
      2 ^ G.card * ∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - W.card).choose i := by
    rw [Nat.card_prod, hcard_powerset, hcard_ball]
  rw [hcard_dom, hcard_dual] at hcard_le
  have hW_le_n : W.card ≤ Fintype.card ι := Finset.card_le_univ W
  have hW_le_2tm : W.card ≤ 2 * t * G.card := by
    calc W.card ≤ ∑ g ∈ G, (Symp.support g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ G, (2 * t) := Finset.sum_le_sum fun g hg => (hGmem g hg).2.2
      _ = G.card * (2 * t) := by simp
      _ = 2 * t * G.card := mul_comm _ _
  refine ⟨G.card, Finset.card_pos.2 hGne, W.card, le_min hW_le_n hW_le_2tm, ?_⟩
  calc 2 ^ (S.numLogical + G.card) *
        (∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - W.card).choose i)
      = 2 ^ S.numLogical *
        (2 ^ G.card * ∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - W.card).choose i) := by
        rw [pow_add, mul_assoc]
    _ ≤ 2 ^ S.numLogical * 2 ^ S.rank := Nat.mul_le_mul_left _ hcard_le
    _ = 2 ^ Fintype.card ι := by rw [← pow_add, add_comm, S.rank_add_numLogical]

/-- Monotone form of `exists_disjoint_degenerate_hamming` with `w` replaced by `2 * t * m`. -/
theorem exists_disjoint_degenerate_hamming_le {S : StabCode ι} {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (hdeg : S.IsDegenerateFor t) :
    ∃ m ≥ 1,
      2 ^ (S.numLogical + m) *
        (∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - 2 * t * m).choose i) ≤
        2 ^ Fintype.card ι := by
  obtain ⟨m, hm, w, hw, hbound⟩ := exists_disjoint_degenerate_hamming hd hdeg
  have hw2 : w ≤ 2 * t * m := (le_min_iff.1 hw).2
  refine ⟨m, hm, le_trans ?_ hbound⟩
  refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => ?_)
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose i (Nat.sub_le_sub_left hw2 _))

end DisjointPacking

/-! ### Volume bounds and Nemec–Tansuwannont Corollary 1 for every `t ≥ 1` -/

namespace DegenerateHammingAll

theorem vol_pos (t r : ℕ) : 1 ≤ QCode.volume t r := by
  have h0 : (0 : ℕ) ∈ range (t + 1) := Finset.mem_range.2 (Nat.succ_pos t)
  have hle : 3 ^ 0 * r.choose 0 ≤ ∑ i ∈ range (t + 1), 3 ^ i * r.choose i :=
    Finset.single_le_sum (f := fun i => 3 ^ i * r.choose i) (fun _ _ => Nat.zero_le _) h0
  rw [QCode.volume]
  simpa only [pow_zero, Nat.choose_zero_right, mul_one] using hle

theorem vol_mono {t r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : QCode.volume t r₁ ≤ QCode.volume t r₂ :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose i h)

/-- Bernoulli ratio bound: for `t ≥ 1`, `r ≥ 4 t²`, and `i ≤ t`,
`(r + 2t choose i) ≤ 2 * (r choose i)`. -/
theorem choose_add_le_two_mul {t r i : ℕ} (ht : 1 ≤ t) (hr : 4 * t ^ 2 ≤ r) (hi : i ≤ t) :
    (r + 2 * t).choose i ≤ 2 * r.choose i := by
  have hratio : ∀ j ≤ t,
      (1 : ℝ) - (2 * (t : ℝ) * j) / ((r : ℝ) + t) ≤
        (r.choose j : ℝ) / ((r + 2 * t).choose j : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ t := by omega
      have hih := ih hj_le
      have hrt_pos : (0 : ℝ) < (r : ℝ) + t := by positivity
      have hrec1 : (r.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((r : ℝ) - j) * (r.choose j : ℝ) := by
        have hnat := Nat.choose_succ_right_eq r j
        have hcast : ((r.choose (j + 1) * (j + 1) : ℕ) : ℝ) =
            ((r.choose j * (r - j) : ℕ) : ℝ) := congrArg Nat.cast hnat
        have hjr : j ≤ r := by nlinarith
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjr] at hcast
        push_cast at hcast
        linarith
      have hrec2 : ((r + 2 * t).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((r : ℝ) + 2 * t - j) * ((r + 2 * t).choose j : ℝ) := by
        have hnat := Nat.choose_succ_right_eq (r + 2 * t) j
        have hcast : (((r + 2 * t).choose (j + 1) * (j + 1) : ℕ) : ℝ) =
            (((r + 2 * t).choose j * (r + 2 * t - j) : ℕ) : ℝ) := congrArg Nat.cast hnat
        have hjr2 : j ≤ r + 2 * t := by nlinarith
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjr2] at hcast
        push_cast at hcast
        linarith
      have hcj_pos : (0 : ℝ) < ((r + 2 * t).choose j : ℝ) := by
        exact_mod_cast Nat.choose_pos (by nlinarith : j ≤ r + 2 * t)
      have hcj1_pos : (0 : ℝ) < ((r + 2 * t).choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by nlinarith : j + 1 ≤ r + 2 * t)
      have hden_pos : (0 : ℝ) < (r : ℝ) + 2 * t - j := by
        have : (j : ℝ) ≤ t := by exact_mod_cast hj_le
        linarith [show (0 : ℝ) ≤ r by positivity, show (1 : ℝ) ≤ t by exact_mod_cast ht]
      have hstep : (r.choose (j + 1) : ℝ) / ((r + 2 * t).choose (j + 1) : ℝ) =
          (((r : ℝ) - j) / ((r : ℝ) + 2 * t - j)) *
            ((r.choose j : ℝ) / ((r + 2 * t).choose j : ℝ)) := by
        have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
        have h1 : (r.choose (j + 1) : ℝ) =
            ((r : ℝ) - j) * (r.choose j : ℝ) / ((j : ℝ) + 1) := by
          field_simp; linarith
        have h2 : ((r + 2 * t).choose (j + 1) : ℝ) =
            ((r : ℝ) + 2 * t - j) * ((r + 2 * t).choose j : ℝ) / ((j : ℝ) + 1) := by
          field_simp; linarith
        rw [h1, h2]
        field_simp
      rw [hstep]
      have hfac1 : (1 : ℝ) - 2 * (t : ℝ) / ((r : ℝ) + t) ≤
          ((r : ℝ) - j) / ((r : ℝ) + 2 * t - j) := by
        have heq : ((r : ℝ) - j) / ((r : ℝ) + 2 * t - j) =
            1 - 2 * (t : ℝ) / ((r : ℝ) + 2 * t - j) := by
          field_simp; ring
        rw [heq]
        have hle_den : (r : ℝ) + t ≤ (r : ℝ) + 2 * t - j := by
          have : (j : ℝ) ≤ t := by exact_mod_cast hj_le
          linarith
        have hdiv : 2 * (t : ℝ) / ((r : ℝ) + 2 * t - j) ≤ 2 * (t : ℝ) / ((r : ℝ) + t) :=
          div_le_div_of_nonneg_left (by positivity) hrt_pos hle_den
        linarith
      have hnonneg1 : (0 : ℝ) ≤ 1 - 2 * (t : ℝ) / ((r : ℝ) + t) := by
        rw [sub_nonneg, div_le_one hrt_pos]
        have hr' : 4 * (t : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
        have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
        nlinarith
      have hnonneg2 : (0 : ℝ) ≤ 1 - (2 * (t : ℝ) * j) / ((r : ℝ) + t) := by
        rw [sub_nonneg, div_le_one hrt_pos]
        have hr' : 4 * (t : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
        have hj' : (j : ℝ) ≤ t := by exact_mod_cast hj_le
        have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
        nlinarith
      have hmul := mul_le_mul hfac1 hih hnonneg2 (le_trans hnonneg1 hfac1)
      have hbern : (1 : ℝ) - (2 * (t : ℝ) * ((j : ℝ) + 1)) / ((r : ℝ) + t) ≤
          (1 - 2 * (t : ℝ) / ((r : ℝ) + t)) * (1 - (2 * (t : ℝ) * j) / ((r : ℝ) + t)) := by
        have hprod : 0 ≤ (2 * (t : ℝ) / ((r : ℝ) + t)) * ((2 * (t : ℝ) * j) / ((r : ℝ) + t)) := by
          positivity
        have halg : (1 - 2 * (t : ℝ) / ((r : ℝ) + t)) * (1 - (2 * (t : ℝ) * j) / ((r : ℝ) + t)) -
            (1 - (2 * (t : ℝ) * ((j : ℝ) + 1)) / ((r : ℝ) + t)) =
            (2 * (t : ℝ) / ((r : ℝ) + t)) * ((2 * (t : ℝ) * j) / ((r : ℝ) + t)) := by
          field_simp; ring
        linarith
      push_cast
      exact le_trans hbern hmul
  have hhalf : (1 / 2 : ℝ) ≤ (r.choose i : ℝ) / ((r + 2 * t).choose i : ℝ) := by
    have h1 := hratio i hi
    have hrt_pos : (0 : ℝ) < (r : ℝ) + t := by positivity
    have h2 : (2 * (t : ℝ) * i) / ((r : ℝ) + t) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hrt_pos (by norm_num : (0 : ℝ) < 2)]
      have hr' : 4 * (t : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
      have hi' : (i : ℝ) ≤ t := by exact_mod_cast hi
      have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
      nlinarith
    linarith
  have hpos : (0 : ℝ) < ((r + 2 * t).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (by nlinarith : i ≤ r + 2 * t)
  rw [le_div_iff₀ hpos] at hhalf
  have hreal : ((r + 2 * t).choose i : ℝ) ≤ 2 * (r.choose i : ℝ) := by linarith
  exact_mod_cast hreal

/-- Doubling bound on `QCode.volume t`: for `t ≥ 1` and `r ≥ 4 t²`,
    `QCode.volume t (r + 2t) ≤ 2 * QCode.volume t r`. -/
theorem vol_add_le_two_mul {t r : ℕ} (ht : 1 ≤ t) (hr : 4 * t ^ 2 ≤ r) :
    QCode.volume t (r + 2 * t) ≤ 2 * QCode.volume t r := by
  rw [QCode.volume, QCode.volume, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc 3 ^ i * (r + 2 * t).choose i
      ≤ 3 ^ i * (2 * r.choose i) := Nat.mul_le_mul_left _ (choose_add_le_two_mul ht hr hi')
    _ = 2 * (3 ^ i * r.choose i) := by ring

/-- Iterated doubling bound on `QCode.volume t` when the reduced length stays at least `4 t²`. -/
theorem vol_le_pow_mul_vol {t n m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hrem : 4 * t ^ 2 ≤ n - 2 * t * m) :
    2 * QCode.volume t (n - 2 * t) ≤ 2 ^ m * QCode.volume t (n - 2 * t * m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : 1 ≤ 4 * t ^ 2 := by nlinarith
    have hmul : 2 * t * (k + 1 + 1) = 2 * t * (k + 1) + 2 * t := by ring
    have h1 : n - 2 * t * (k + 1) = (n - 2 * t * (k + 1 + 1)) + 2 * t := by omega
    have hstep : QCode.volume t (n - 2 * t * (k + 1)) ≤ 2 * QCode.volume t (n - 2 * t * (k + 1 + 1))
        := by
      rw [h1]
      exact vol_add_le_two_mul ht hrem
    have hih := ih (by omega) (by omega)
    calc 2 * QCode.volume t (n - 2 * t)
        ≤ 2 ^ (k + 1) * QCode.volume t (n - 2 * t * (k + 1)) := hih
      _ ≤ 2 ^ (k + 1) * (2 * QCode.volume t (n - 2 * t * (k + 1 + 1))) :=
          Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (k + 1 + 1) * QCode.volume t (n - 2 * t * (k + 1 + 1)) := by ring

/-- Crude polynomial upper bound `QCode.volume t r ≤ (t + 1) * 3^t * (r + 1)^t`. -/
theorem vol_le_poly (t r : ℕ) : QCode.volume t r ≤ (t + 1) * 3 ^ t * (r + 1) ^ t := by
  calc QCode.volume t r = ∑ i ∈ range (t + 1), 3 ^ i * r.choose i := rfl
    _ ≤ ∑ _i ∈ range (t + 1), (3 ^ t * (r + 1) ^ t) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hi') ?_
        calc r.choose i ≤ r ^ i := by
              rw [Nat.choose_eq_descFactorial_div_factorial]
              exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow r i)
          _ ≤ (r + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ r) i
          _ ≤ (r + 1) ^ t := Nat.pow_le_pow_right (Nat.succ_pos r) hi'
    _ = (t + 1) * (3 ^ t * (r + 1) ^ t) := by simp
    _ = (t + 1) * 3 ^ t * (r + 1) ^ t := by ring

/-- For every `t ≥ 1`, there exists `N` such that `2 * QCode.volume t (n - 2t) ≤ 2^m * QCode.volume
    t (n - 2t m)`
for every `n ≥ N` and every `m ≥ 1`. -/
theorem exists_threshold_vol_ineq {t : ℕ} (ht : 1 ≤ t) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ 1,
      2 * QCode.volume t (n - 2 * t) ≤ 2 ^ m * QCode.volume t (n - 2 * t * m) := by
  set C : ℕ := 2 * (t + 1) * 3 ^ t * (4 * t ^ 2 + 6 * t + 1) ^ t
  have hlim : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ t / (2 : ℝ) ^ M) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  have hev := (tendsto_order.1 hlim).2 (1 / ((C : ℝ) + 1)) (by positivity)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hev
  set M : ℕ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_bound : C * M ^ t ≤ 2 ^ M := by
    have hlt := hM₀ M (le_max_left _ _)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hCpos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ h2pos hCpos] at hlt
    have hreal : (C : ℝ) * (M : ℝ) ^ t ≤ (2 : ℝ) ^ M := by
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) M) t]
    exact_mod_cast hreal
  have hvolM : 2 * QCode.volume t (4 * t ^ 2 + 2 * t * (M + 2)) ≤ 2 ^ M := by
    calc 2 * QCode.volume t (4 * t ^ 2 + 2 * t * (M + 2))
        ≤ 2 * ((t + 1) * 3 ^ t * (4 * t ^ 2 + 2 * t * (M + 2) + 1) ^ t) :=
          Nat.mul_le_mul_left _ (vol_le_poly t _)
      _ ≤ 2 * ((t + 1) * 3 ^ t * ((4 * t ^ 2 + 6 * t + 1) * M) ^ t) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ t))
          nlinarith
      _ = C * M ^ t := by rw [mul_pow]; simp only [C]; ring
      _ ≤ 2 ^ M := hM_bound
  set N : ℕ := 4 * t ^ 2 + 2 * t * (M + 1)
  refine ⟨N, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn m hm
    by_cases hbase : n < N + 2 * t
    · by_cases hrem : 4 * t ^ 2 ≤ n - 2 * t * m
      · exact vol_le_pow_mul_vol ht hm hrem
      · have hm_ge : M ≤ m := by
          have : 2 * t * (M + 1) < 2 * t * m := by omega
          nlinarith
        have hM2 : 2 * t * (M + 2) = 2 * t * (M + 1) + 2 * t := by ring
        calc 2 * QCode.volume t (n - 2 * t)
            ≤ 2 * QCode.volume t (4 * t ^ 2 + 2 * t * (M + 2)) :=
              Nat.mul_le_mul_left _ (vol_mono (by omega))
          _ ≤ 2 ^ M := hvolM
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge
          _ ≤ 2 ^ m * QCode.volume t (n - 2 * t * m) := Nat.le_mul_of_pos_right _ (vol_pos _ _)
    · -- Inductive step `n = n' + 2t` with `n' ≥ N`.
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp
      · set n' := n - 2 * t
        set m' := m - 1
        have hn'_lt : n' < n := by omega
        have hn'_ge : N ≤ n' := by omega
        have hih := ih n' hn'_lt hn'_ge m' (by omega)
        have hsub : n - 2 * t * m = n' - 2 * t * m' := by
          have : 2 * t * m = 2 * t + 2 * t * m' := by
            have : m = m' + 1 := by omega
            rw [this]; ring
          omega
        have h2tM : 2 * t ≤ 2 * t * (M + 1) := by nlinarith
        have hdouble : QCode.volume t n' ≤ 2 * QCode.volume t (n' - 2 * t) := by
          have hadd : n' = (n' - 2 * t) + 2 * t := by omega
          conv_lhs => rw [hadd]
          exact vol_add_le_two_mul ht (by omega)
        calc 2 * QCode.volume t (n - 2 * t) = 2 * QCode.volume t n' := rfl
          _ ≤ 2 * (2 * QCode.volume t (n' - 2 * t)) := Nat.mul_le_mul_left _ hdouble
          _ ≤ 2 * (2 ^ m' * QCode.volume t (n' - 2 * t * m')) := Nat.mul_le_mul_left _ hih
          _ = 2 ^ m * QCode.volume t (n - 2 * t * m) := by
              rw [← hsub, ← mul_assoc, ← pow_succ', show m' + 1 = m by omega]

/-! ### Explicit `t = 2` (`n ≥ 57`) and `t = 1` (`n ≥ 11`) inequalities -/

theorem vol_two_eq (r : ℕ) : QCode.volume 2 r = 1 + 3 * r + 9 * (r * (r - 1) / 2) := by
  simp only [QCode.volume, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right,
    Nat.choose_two_right]
  ring

theorem vol_two_add_four_le {r : ℕ} (hr : 10 ≤ r) : QCode.volume 2 (r + 4) ≤ 2 * QCode.volume 2 r :=
    by
  rw [vol_two_eq, vol_two_eq]
  have hev : Even (r * (r - 1)) := Nat.even_mul_pred_self r
  obtain ⟨q, hq⟩ := hev
  have hq2 : r * (r - 1) = 2 * q := by omega
  have hnum : (r + 4) * (r + 4 - 1) = 2 * (q + 4 * r + 6) := by
    have : r + 4 - 1 = r + 3 := by omega
    rw [this]
    rcases r with _ | r'
    · omega
    · simp only [Nat.add_sub_cancel] at hq2 ⊢
      linarith
  rw [hq2, hnum, Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]
  have hquad : 2 * (33 * r + 65) ≤ 9 * (2 * q) := by
    rw [← hq2]
    rcases r with _ | r'
    · omega
    · simp only [Nat.add_sub_cancel]
      nlinarith
  omega

theorem vol_two_ineq_of_ge_57 :
    ∀ n ≥ 57, ∀ m ≥ 1, 2 * QCode.volume 2 (n - 4) ≤ 2 ^ m * QCode.volume 2 (n - 4 * m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn m hm
    by_cases hbase : n ≤ 60
    · by_cases hm15 : 15 ≤ m
      · calc 2 * QCode.volume 2 (n - 4) ≤ 2 * QCode.volume 2 56 :=
          Nat.mul_le_mul_left _ (vol_mono (by omega))
          _ ≤ 2 ^ 15 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm15
          _ ≤ 2 ^ m * QCode.volume 2 (n - 4 * m) := Nat.le_mul_of_pos_right _ (vol_pos _ _)
      · interval_cases n <;> interval_cases m <;> decide
    · rcases eq_or_lt_of_le hm with rfl | hm2
      · simp
      · set n' := n - 4
        set m' := m - 1
        have hih := ih n' (by omega) (by omega) m' (by omega)
        have hsub : n - 4 * m = n' - 4 * m' := by omega
        have hdouble : QCode.volume 2 n' ≤ 2 * QCode.volume 2 (n' - 4) := by
          have hadd : n' = (n' - 4) + 4 := by omega
          conv_lhs => rw [hadd]
          exact vol_two_add_four_le (by omega)
        calc 2 * QCode.volume 2 (n - 4) = 2 * QCode.volume 2 n' := rfl
          _ ≤ 2 * (2 * QCode.volume 2 (n' - 4)) := Nat.mul_le_mul_left _ hdouble
          _ ≤ 2 * (2 ^ m' * QCode.volume 2 (n' - 4 * m')) := Nat.mul_le_mul_left _ hih
          _ = 2 ^ m * QCode.volume 2 (n - 4 * m) := by
              rw [← hsub, ← mul_assoc, ← pow_succ', show m' + 1 = m by omega]

theorem vol_one_eq (r : ℕ) : QCode.volume 1 r = 1 + 3 * r := by
  simp only [QCode.volume, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right]
  ring

theorem vol_one_ineq_of_ge_11 :
    ∀ n ≥ 11, ∀ m ≥ 1, 2 * QCode.volume 1 (n - 2) ≤ 2 ^ m * QCode.volume 1 (n - 2 * m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn m hm
    by_cases hbase : n ≤ 12
    · by_cases hm6 : 6 ≤ m
      · calc 2 * QCode.volume 1 (n - 2) ≤ 2 * QCode.volume 1 10 :=
          Nat.mul_le_mul_left _ (vol_mono (by omega))
          _ ≤ 2 ^ 6 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm6
          _ ≤ 2 ^ m * QCode.volume 1 (n - 2 * m) := Nat.le_mul_of_pos_right _ (vol_pos _ _)
      · interval_cases n <;> interval_cases m <;> decide
    · rcases eq_or_lt_of_le hm with rfl | hm2
      · simp
      · set n' := n - 2
        set m' := m - 1
        have hih := ih n' (by omega) (by omega) m' (by omega)
        have hsub : n - 2 * m = n' - 2 * m' := by omega
        have hdouble : QCode.volume 1 n' ≤ 2 * QCode.volume 1 (n' - 2) := by
          rw [vol_one_eq, vol_one_eq]; omega
        calc 2 * QCode.volume 1 (n - 2) = 2 * QCode.volume 1 n' := rfl
          _ ≤ 2 * (2 * QCode.volume 1 (n' - 2)) := Nat.mul_le_mul_left _ hdouble
          _ ≤ 2 * (2 ^ m' * QCode.volume 1 (n' - 2 * m')) := Nat.mul_le_mul_left _ hih
          _ = 2 ^ m * QCode.volume 1 (n - 2 * m) := by
              rw [← hsub, ← mul_assoc, ← pow_succ', show m' + 1 = m by omega]

/-! ### Small-length (`5 ≤ n ≤ 10`) certificates for Nemec–Tansuwannont Corollary 2 (`t = 1`) -/

open DegenerateHammingTwo in
/-- Decidable check of a sparse degenerate shadow-LP certificate at `d = 3`. -/
def certOK1 (n : ℕ) (c : Cert) : Bool :=
  c.cB.all (fun p => decide (p.1 ≤ n) && (decide (p.1 < 3) || decide (p.2 ≤ 0))) &&
  c.cS.all (fun p => decide (p.1 ≤ n) && decide (0 ≤ p.2)) &&
  (List.range n).all (fun i => decide (0 ≤ wFast n (n - c.k0) c.cB c.cS (i + 1))) &&
  (List.range 2).all (fun i =>
    decide (0 < wFast n (n - c.k0) c.cB c.cS 0 + wFast n (n - c.k0) c.cB c.cS (i + 1))) &&
  decide (2 ^ c.k0 * QCode.volume 1 (n - 2) ≤ 2 ^ n) &&
  decide (c.k0 ≤ n)

/-- Sparse integer dual certificates excluding degenerate `[[n, k0(n), 3]]` codes for
`5 ≤ n ≤ 10`. -/
def cert1 : ℕ → DegenerateHammingTwo.Cert
  | 5 => ⟨1, [(0, 7), (1, 1), (2, 1)], []⟩
  | 6 => ⟨2, [(0, 9), (1, 0), (2, 1)], []⟩
  | 7 => ⟨3, [(0, 12), (1, -1), (2, 1)], []⟩
  | 8 => ⟨3, [(0, 12), (1, 2), (2, 1)], []⟩
  | 9 => ⟨4, [(0, 12), (1, 0), (2, 1)], []⟩
  | 10 => ⟨5, [(0, 17), (1, -1), (2, 1)], []⟩
  | _ => ⟨0, [], []⟩

theorem certOK1_cert1 {n : ℕ} (h1 : 5 ≤ n) (h2 : n ≤ 10) : certOK1 n (cert1 n) = true := by
  interval_cases n <;> rfl

open DegenerateHammingTwo in
theorem not_distGE_three_of_certOK1 {ι : Type} [Fintype ι] (S : StabCode ι) {c : Cert}
    (hc : certOK1 (Fintype.card ι) c = true) (hk : S.numLogical = c.k0)
    (hdeg : S.IsDegenerateFor 1) : ¬ S.DistGE 3 := by
  set n := Fintype.card ι
  simp only [certOK1, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hB, hS⟩, hpos⟩, h0⟩, -⟩, -⟩ := hc
  have hr : S.rank = n - c.k0 := by have := S.rank_add_numLogical; omega
  have hBn : ∀ p ∈ c.cB, p.1 ≤ n := fun p hp => (hB p hp).1
  have hSn : ∀ p ∈ c.cS, p.1 ≤ n := fun p hp => (hS p hp).1
  refine not_distGE_of_shadowLP_degenerate S (ofList c.cB) (ofList c.cS) ?_ ?_ ?_ ?_ ?_
  · intro j _ hj
    refine ofList_nonpos _ _ fun p hp hpj => ?_
    rcases (hB p hp).2 with h | h
    · omega
    · exact h
  · exact fun j _ => ofList_nonneg _ _ fun p hp => (hS p hp).2
  · intro i hi hi0
    rw [hr, shadowLPWeight_ofList hBn hSn]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact hpos m (by have := mem_range.1 hi; omega)
  · intro i hi0 hi3
    rw [hr, shadowLPWeight_ofList hBn hSn, shadowLPWeight_ofList hBn hSn]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact h0 m (by omega)
  · obtain ⟨j, hj0, hj2, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hdeg
    exact ⟨j, hj0, by omega, hpos⟩

theorem pow_mul_vol1_le {n : ℕ} {c : DegenerateHammingTwo.Cert} (hc : certOK1 n c = true) :
    2 ^ c.k0 * QCode.volume 1 (n - 2) ≤ 2 ^ n := by
  simp only [certOK1, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

end DegenerateHammingAll

/-! ### Main theorems -/

open DegenerateHammingAll

/-- **Nemec–Tansuwannont, Corollary 1 (arXiv:2306.00048), for every `t ≥ 1`.** For every `t ≥ 1`
there exists `N(t) ∈ ℕ` such that every degenerate `[[n, k, 2t + 1]]` stabilizer code with
`n ≥ N(t)` satisfies `2 ^ (k + 1) * ∑_{i ≤ t} 3 ^ i * (n - 2t choose i) ≤ 2 ^ n`. -/
theorem degenerate_hamming_asymptotic {t : ℕ} (ht : 1 ≤ t) :
    ∃ N : ℕ, ∀ {ι : Type*} [Fintype ι] (S : StabCode ι),
      N ≤ Fintype.card ι → S.DistGE (2 * t + 1) → S.IsDegenerateFor t →
      2 ^ (S.numLogical + 1) *
        (∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι - 2 * t).choose i) ≤
        2 ^ Fintype.card ι := by
  obtain ⟨N, hN⟩ := exists_threshold_vol_ineq ht
  refine ⟨N, fun {ι} _ S hn hd hdeg => ?_⟩
  obtain ⟨m, hm, hbound⟩ := exists_disjoint_degenerate_hamming_le hd hdeg
  have hvol := hN (Fintype.card ι) hn m hm
  calc 2 ^ (S.numLogical + 1) * QCode.volume t (Fintype.card ι - 2 * t)
      = 2 ^ S.numLogical * (2 * QCode.volume t (Fintype.card ι - 2 * t)) := by
        rw [pow_succ, mul_assoc]
    _ ≤ 2 ^ S.numLogical * (2 ^ m * QCode.volume t (Fintype.card ι - 2 * t * m)) :=
        Nat.mul_le_mul_left _ hvol
    _ = 2 ^ (S.numLogical + m) * QCode.volume t (Fintype.card ι - 2 * t * m) := by
        rw [pow_add, ← mul_assoc]
    _ ≤ 2 ^ Fintype.card ι := hbound

/-- **Nemec–Tansuwannont, Corollary 1 (arXiv:2306.00048), at `t = 2`, for all `n ≥ 57`.**
Strengthens their `N(2) = 60` to `57`. -/
theorem degenerate_hamming_two_of_card_ge_57 {ι : Type*} [Fintype ι] (S : StabCode ι)
    (hn : 57 ≤ Fintype.card ι) (hd : S.DistGE 5) (hdeg : S.IsDegenerateFor 2) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range 3, 3 ^ i * (Fintype.card ι - 4).choose i ≤
      2 ^ Fintype.card ι := by
  obtain ⟨m, hm, hbound⟩ := exists_disjoint_degenerate_hamming_le (t := 2) hd hdeg
  have hvol := vol_two_ineq_of_ge_57 (Fintype.card ι) hn m hm
  calc 2 ^ (S.numLogical + 1) * QCode.volume 2 (Fintype.card ι - 4)
      = 2 ^ S.numLogical * (2 * QCode.volume 2 (Fintype.card ι - 4)) := by
        rw [pow_succ, mul_assoc]
    _ ≤ 2 ^ S.numLogical * (2 ^ m * QCode.volume 2 (Fintype.card ι - 4 * m)) :=
        Nat.mul_le_mul_left _ hvol
    _ = 2 ^ (S.numLogical + m) * QCode.volume 2 (Fintype.card ι - 4 * m) := by
        rw [pow_add, ← mul_assoc]
    _ ≤ 2 ^ Fintype.card ι := hbound

/-- **Nemec–Tansuwannont, Corollary 1 (arXiv:2306.00048), at `t = 2`, for every `n : ℕ`.**
Every degenerate `[[n, k, 5]]` stabilizer code on any finite number of qubits satisfies
`2 ^ (k + 1) * ∑_{i ≤ 2} 3 ^ i * (n - 4 choose i) ≤ 2 ^ n` (their eq. (18) at `t = 2`), settling
the open short-length question at `t = 2` completely in Lean by combining
`StabCode.degenerate_hamming_two_of_card_le_59` (`n ≤ 59`) and
`StabCode.degenerate_hamming_two_of_card_ge_57` (`n ≥ 57`). -/
theorem degenerate_hamming_two {ι : Type} [Fintype ι] (S : StabCode ι)
    (hd : S.DistGE 5) (hdeg : S.IsDegenerateFor 2) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range 3, 3 ^ i * (Fintype.card ι - 4).choose i ≤
      2 ^ Fintype.card ι := by
  by_cases hn : Fintype.card ι ≤ 59
  · exact degenerate_hamming_two_of_card_le_59 S hn hd hdeg
  · exact degenerate_hamming_two_of_card_ge_57 S (by omega) hd hdeg

/-- **Nemec–Tansuwannont, Corollary 2 (arXiv:2306.00048), for `n ≥ 11`.** -/
theorem degenerate_hamming_one_of_card_ge_11 {ι : Type*} [Fintype ι] (S : StabCode ι)
    (hn : 11 ≤ Fintype.card ι) (hd : S.DistGE 3) (hdeg : S.IsDegenerateFor 1) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range 2, 3 ^ i * (Fintype.card ι - 2).choose i ≤
      2 ^ Fintype.card ι := by
  obtain ⟨m, hm, hbound⟩ := exists_disjoint_degenerate_hamming_le (t := 1) hd hdeg
  have hvol := vol_one_ineq_of_ge_11 (Fintype.card ι) hn m hm
  calc 2 ^ (S.numLogical + 1) * QCode.volume 1 (Fintype.card ι - 2)
      = 2 ^ S.numLogical * (2 * QCode.volume 1 (Fintype.card ι - 2)) := by
        rw [pow_succ, mul_assoc]
    _ ≤ 2 ^ S.numLogical * (2 ^ m * QCode.volume 1 (Fintype.card ι - 2 * m)) :=
        Nat.mul_le_mul_left _ hvol
    _ = 2 ^ (S.numLogical + m) * QCode.volume 1 (Fintype.card ι - 2 * m) := by
        rw [pow_add, ← mul_assoc]
    _ ≤ 2 ^ Fintype.card ι := hbound

/-- **Nemec–Tansuwannont, Corollary 2 (arXiv:2306.00048), for every `n : ℕ`.**
Every degenerate `[[n, k, 3]]` stabilizer code satisfies
`2 ^ (k + 1) * (1 + 3 * (n - 2)) ≤ 2 ^ n` (their eq. (18) at `t = 1`). -/
theorem degenerate_hamming_one {ι : Type} [Fintype ι] (S : StabCode ι)
    (hd : S.DistGE 3) (hdeg : S.IsDegenerateFor 1) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range 2, 3 ^ i * (Fintype.card ι - 2).choose i ≤
      2 ^ Fintype.card ι := by
  by_cases hn : 11 ≤ Fintype.card ι
  · exact degenerate_hamming_one_of_card_ge_11 S hn hd hdeg
  · change 2 ^ (S.numLogical + 1) * QCode.volume 1 (Fintype.card ι - 2) ≤ 2 ^ Fintype.card ι
    by_cases hsmall : Fintype.card ι ≤ 4
    · have hk : S.numLogical = 0 := by
        by_contra hk
        have := rains_odd 1 (by norm_num) (by norm_num) S (by omega) hd
        omega
      have hn1 : 1 ≤ Fintype.card ι := by
        obtain ⟨j, hj0, -, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hdeg
        by_contra h
        have := S.weightCount_eq_zero_of_card_lt (j := j) (by omega)
        omega
      rw [hk]
      generalize Fintype.card ι = n at hsmall hn1
      interval_cases n <;> decide
    · by_contra hlt
      have hc := certOK1_cert1 (n := Fintype.card ι) (by omega) (by omega)
      have hk0 : (cert1 (Fintype.card ι)).k0 ≤ S.numLogical := by
        by_contra h
        have h1 : 2 ^ (S.numLogical + 1) ≤ 2 ^ (cert1 (Fintype.card ι)).k0 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := pow_mul_vol1_le hc
        exact hlt (le_trans (Nat.mul_le_mul_right _ h1) h2)
      obtain ⟨T, hT, hTd, hTdeg⟩ := exists_numLogical_eq_of_le S hd hdeg hk0
      exact not_distGE_three_of_certOK1 T hc hT hTdeg hTd

end StabCode
