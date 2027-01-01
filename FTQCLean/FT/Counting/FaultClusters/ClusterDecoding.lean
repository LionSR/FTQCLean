/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterDensity
import FTQCLean.Stabilizer.Distance

/-!
# Minimum-weight decoding of clusters of errors

Let `δ` be a distance of the qubits such that the qubits of every check are at distance at most `1`
from each other.

* `restrict γ v`: the part of the error `v` on the qubits in `γ`.
* `add_mem_hat`: **if the errors are on a set `Φ` with small clusters, the minimum-weight decoder
  corrects them.** Consider the connected parts of error times correction. A part with fewer than
  `d` qubits is a stabilizer, where `d` is the distance of the code. In a part `γ` with at least `d`
  qubits less than half of the qubits have an error (`ClusterDensity.card_inter_le`), so that the
  correction would not have minimum weight.
-/

open Finset ClusterBound ClusterCount ClusterDensity

namespace ClusterDecoding

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The part of `v` on the sites in `γ`. -/
def restrict (γ : Finset ι) (v : Symp ι F2) : Symp ι F2 :=
  Symp.mk (fun i => if i ∈ γ then Symp.x v i else 0) fun i => if i ∈ γ then Symp.z v i else 0

theorem support_restrict (γ : Finset ι) (v : Symp ι F2) :
    Symp.support (restrict γ v) = γ ∩ Symp.support v := by
  ext i
  simp only [Symp.mem_support, restrict, Symp.mk_inl, Symp.mk_inr, mem_inter]
  by_cases h : i ∈ γ <;> simp [h]

omit [Fintype ι] in
/-- An error is the sum of its parts. -/
theorem sum_restrict {c : Finset ι → Finset ι → Prop} {Φ : Finset ι} {D : Finset (Finset ι)}
    (hD : IsDecomp c Φ D) {v : Symp ι F2} (hv : ∀ i ∉ Φ, Symp.x v i = 0 ∧ Symp.z v i = 0) :
    ∑ γ ∈ D, restrict γ v = v := by
  have key : ∀ (u : ι → F2), (∀ i ∉ Φ, u i = 0) → ∀ i,
      ∑ γ ∈ D, (if i ∈ γ then u i else 0) = u i := by
    intro u hu i
    by_cases h : i ∈ Φ
    · obtain ⟨γ, hγ, hi⟩ := (hD.mem_iff i).1 h
      rw [sum_eq_single_of_mem γ hγ fun γ' hγ' hne => ite_eq_right fun h' =>
        Finset.disjoint_left.1 (hD.disj γ' hγ' γ hγ hne) h' hi, ite_eq_left hi]
    · rw [hu i h]; simp
  funext j
  rw [Finset.sum_apply]
  rcases j with i | i
  · exact key (Symp.x v) (fun i hi => (hv i hi).1) i
  · exact key (Symp.z v) (fun i hi => (hv i hi).2) i

/-- The relation whose clusters are the connected parts. -/
def apart (δ : ι → ι → ℕ) (S T : Finset ι) : Prop := ∀ x ∈ S, ∀ y ∈ T, 1 < δ x y

omit [Fintype ι] [DecidableEq ι] in
theorem isFar_apart {δ : ι → ι → ℕ} (hδ : ∀ x y, δ x y = δ y x) : IsFar (apart δ) where
  symm h x hx y hy := by rw [hδ]; exact h y hy x hx
  mono hS h x hx y hy := h x (hS hx) y hy

omit [Fintype ι] [DecidableEq ι] in
/-- The connected parts are connected. -/
theorem connected_of_irred {δ : ι → ι → ℕ} (hδ : ∀ x y, δ x y = δ y x) {γ : Finset ι}
    (h : Irred (apart δ) γ) : Connected δ γ := by
  classical
  intro A hA hne hAγ
  by_contra hno
  push Not at hno
  have hB : (γ \ A).Nonempty := sdiff_nonempty.2 fun h' => hAγ (Subset.antisymm hA h')
  have hAB : A ≠ γ \ A := fun h' => by
    obtain ⟨a, ha⟩ := hne
    exact (mem_sdiff.1 (h' ▸ ha)).2 ha
  have hD : IsDecomp (apart δ) γ {A, γ \ A} := by
    refine ⟨?_, fun l => ?_, ?_, ?_⟩
    · intro S hS
      rcases mem_insert.1 hS with rfl | hS
      · exact hne
      · rw [mem_singleton.1 hS]; exact hB
    · by_cases hl : l ∈ A
      · simp [hl, hA hl]
      · simp [hl]
    · intro S hS T hT hST
      rcases mem_insert.1 hS with hS | hS <;> rcases mem_insert.1 hT with hT | hT
      · exact absurd (hS.trans hT.symm) hST
      · rw [hS, mem_singleton.1 hT]; exact disjoint_sdiff
      · rw [hT, mem_singleton.1 hS]; exact sdiff_disjoint
      · exact absurd ((mem_singleton.1 hS).trans (mem_singleton.1 hT).symm) hST
    · have h1 : apart δ A (γ \ A) := fun a ha b hb =>
        hno a ha b (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2
      intro S hS T hT hST
      rcases mem_insert.1 hS with hS | hS <;> rcases mem_insert.1 hT with hT | hT
      · exact absurd (hS.trans hT.symm) hST
      · rw [hS, mem_singleton.1 hT]; exact h1
      · rw [hT, mem_singleton.1 hS]; exact (isFar_apart hδ).symm h1
      · exact absurd ((mem_singleton.1 hS).trans (mem_singleton.1 hT).symm) hST
  have h2 := h.2 _ hD
  have h3 : A ∈ ({γ} : Finset (Finset ι)) := h2 ▸ mem_insert_self _ _
  exact hAγ (mem_singleton.1 h3)

/-- Restriction preserves a zero check when the check cannot meet both the chosen set
and the remaining support. This form does not require a metric or a full partition. -/
theorem form_restrict_of_separation {v g : Symp ι F2} {γ : Finset ι} (h : Symp.form g v = 0)
    (hsep : ∀ i ∈ γ, i ∈ Symp.support g → ∀ j ∈ Symp.support g, j ∈ Symp.support v → j ∈ γ) :
    Symp.form g (restrict γ v) = 0 := by
  have h0 : ∀ i, i ∉ Symp.support g → Symp.x g i = 0 ∧ Symp.z g i = 0 := fun i hi => by
    rw [Symp.mem_support, not_or, not_not, not_not] at hi; exact hi
  have hv0 : ∀ i, i ∉ Symp.support v → Symp.x v i = 0 ∧ Symp.z v i = 0 := fun i hi => by
    rw [Symp.mem_support, not_or, not_not, not_not] at hi; exact hi
  by_cases hm : ∃ i ∈ γ, i ∈ Symp.support g
  · -- the check meets only this part
    obtain ⟨i, hi, hig⟩ := hm
    have h1 : ∀ j ∈ Symp.support g, j ∈ γ ∨ j ∉ Symp.support v := by
      intro j hj
      exact or_iff_not_imp_right.2 fun hv => hsep i hi hig j hj (not_not.1 hv)
    rw [← h, Symp.form_apply, Symp.form_apply]
    congr 1 <;> refine sum_congr rfl fun j _ => ?_
    · by_cases hj : j ∈ Symp.support g
      · rcases h1 j hj with h2 | h2
        · simp [restrict, h2]
        · simp only [restrict, Symp.x_mk]; rw [(hv0 j h2).1]; simp
      · rw [(h0 j hj).2, zero_mul, zero_mul]
    · by_cases hj : j ∈ Symp.support g
      · rcases h1 j hj with h2 | h2
        · simp [restrict, h2]
        · simp only [restrict, Symp.z_mk]; rw [(hv0 j h2).2]; simp
      · rw [(h0 j hj).1, zero_mul, zero_mul]
  · -- the check does not meet this part
    push Not at hm
    rw [Symp.form_apply]
    have e1 : Symp.z g ⬝ᵥ Symp.x (restrict γ v) = 0 := sum_eq_zero fun j _ => by
      by_cases hj : j ∈ γ
      · rw [(h0 j (hm j hj)).2, zero_mul]
      · simp [restrict, hj]
    have e2 : Symp.x g ⬝ᵥ Symp.z (restrict γ v) = 0 := sum_eq_zero fun j _ => by
      by_cases hj : j ∈ γ
      · rw [(h0 j (hm j hj)).1, zero_mul]
      · simp [restrict, hj]
    rw [e1, e2, sub_zero]

/-- **The parts of an error without syndrome have no syndrome**, if checks are local. -/
theorem form_restrict {δ : ι → ι → ℕ} {v g : Symp ι F2} {D : Finset (Finset ι)}
    (hD : IsDecomp (apart δ) (Symp.support v) D)
    (hg : ∀ i ∈ Symp.support g, ∀ j ∈ Symp.support g, δ i j ≤ 1) (h : Symp.form g v = 0)
    {γ : Finset ι} (hγ : γ ∈ D) : Symp.form g (restrict γ v) = 0 := by
  refine form_restrict_of_separation h fun i hi hig j hj hv => ?_
  obtain ⟨γ', hγ', hj'⟩ := (hD.mem_iff j).1 hv
  by_contra hno
  have hne : γ ≠ γ' := fun e => hno (e ▸ hj')
  exact (hD.far γ hγ γ' hγ' hne i hi j hj').not_ge (hg i hig j hj)

/-- A distance of the qubits for which checks are local. -/
structure IsLocal {κ : Type*} (δ : ι → ι → ℕ) (M : κ → Pauli ι) : Prop where
  self : ∀ x, δ x x = 0
  symm : ∀ x y, δ x y = δ y x
  triangle : ∀ x y z, δ x z ≤ δ x y + δ y z
  check : ∀ k, ∀ i ∈ Symp.support (M k).toSymp, ∀ j ∈ Symp.support (M k).toSymp, δ i j ≤ 1

/-- Replacing a correction `e'` by the error `e` on `γ` cannot shorten a minimum-weight
correction when the replacement preserves the syndrome. Cancel the unchanged part. -/
theorem card_inter_le_of_replacement {e e' : Symp ι F2} {γ : Finset ι}
    (h : Symp.weight e' ≤ Symp.weight (e' + restrict γ (e + e'))) :
    #(Symp.support e' ∩ γ) ≤ #(Symp.support e ∩ γ) := by
  set v := e + e' with hv
  have h5 : Symp.support (e' + restrict γ v) ⊆
      (Symp.support e' \ γ) ∪ (Symp.support e ∩ γ) := by
    intro i hi
    by_cases hiγ : i ∈ γ
    · refine mem_union_right _ (mem_inter.2 ⟨?_, hiγ⟩)
      have key : ∀ a b : F2, b + (a + b) = a := by decide
      rw [Symp.mem_support] at hi ⊢
      simp only [Pi.add_apply, restrict, Symp.mk_inl, Symp.mk_inr, hiγ, ite_true, hv,
        Symp.x_apply, Symp.z_apply, key] at hi
      exact hi
    · refine mem_union_left _ (mem_sdiff.2 ⟨?_, hiγ⟩)
      rw [Symp.mem_support] at hi ⊢
      simpa [restrict, hiγ] using hi
  have h6 : #(Symp.support e') = #(Symp.support e' \ γ) + #(Symp.support e' ∩ γ) := by
    rw [add_comm, card_inter_add_card_sdiff]
  have h7 : #(Symp.support (e' + restrict γ v)) ≤
      #(Symp.support e' \ γ) + #(Symp.support e ∩ γ) :=
    (card_le_card h5).trans (card_union_le _ _)
  change #(Symp.support e') ≤ #(Symp.support (e' + restrict γ v)) at h
  omega

omit [DecidableEq ι] in
/-- **Minimum-weight decoding of clusters.** The error `e` is on the sites in `Φ`; all clusters of
`Φ` have `radius` at most the distance `d` of the code; `e'` has the syndrome of `e` and minimum
weight. Then `e + e'` is a stabilizer. -/
theorem add_mem_hat {κ : Type*} {S : StabCode ι} {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {δ : ι → ι → ℕ} (hδ : IsLocal δ M) {d : ℕ} (hd : S.DistGE d) {Φ : Finset ι}
    {D : Finset (Finset ι)} (hD : IsDecomp (farRel δ gap) Φ D) (hr : ∀ T ∈ D, radius #T ≤ d)
    {e e' : Symp ι F2} (he : Symp.support e ⊆ Φ)
    (hs : ∀ k, Symp.form (M k).toSymp e = Symp.form (M k).toSymp e')
    (hmin : ∀ u, (∀ k, Symp.form (M k).toSymp u = Symp.form (M k).toSymp e') →
      Symp.weight e' ≤ Symp.weight u) : e + e' ∈ S.hat := by
  classical
  have h2 : ∀ a : F2, a + a = 0 := by decide
  set v := e + e' with hv
  have hsv : ∀ k, Symp.form (M k).toSymp v = 0 := fun k => by rw [hv, map_add, hs, h2]
  obtain ⟨E, hE, hi⟩ := exists_decomp (isFar_apart hδ.symm) (Symp.support v)
  have hsum : ∑ γ ∈ E, restrict γ v = v := sum_restrict hE fun i hi => by
    rw [Symp.mem_support, not_or, not_not, not_not] at hi; exact hi
  rw [← hsum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hsγ : ∀ k, Symp.form (M k).toSymp (restrict γ v) = 0 := fun k =>
    form_restrict hE (hδ.check k) (hsv k) hγ
  have hsupp : Symp.support (restrict γ v) = γ := by
    rw [support_restrict]; exact inter_eq_left.2 (hE.subset hγ)
  refine StabCode.distGE_iff_symp.1 hd _ ?_ ?_
  · -- it commutes with all stabilizers
    rw [hM.hat_eq, Symp.mem_dual_span]
    rintro _ ⟨k, rfl⟩
    exact hsγ k
  · -- it has fewer than `d` sites
    change #(Symp.support (restrict γ v)) < d
    rw [hsupp]
    by_contra hbig
    push Not at hbig
    have h3 := card_inter_le hδ.self hδ.symm hδ.triangle hD (connected_of_irred hδ.symm (hi γ hγ))
      fun T hT => (hr T hT).trans hbig
    -- replace the correction on `γ` by the error
    have h4 := hmin (e' + restrict γ v) fun k => by rw [map_add, hsγ, add_zero]
    have h5 := card_inter_le_of_replacement (e := e) (e' := e') (γ := γ) h4
    have h8 : γ ⊆ (Symp.support e ∩ γ) ∪ (Symp.support e' ∩ γ) := by
      intro i hiγ
      have h9 := Symp.support_add_subset e e' (hE.subset hγ hiγ)
      rcases mem_union.1 h9 with h | h
      exacts [mem_union_left _ (mem_inter.2 ⟨h, hiγ⟩), mem_union_right _ (mem_inter.2 ⟨h, hiγ⟩)]
    have h9 := (card_le_card h8).trans (card_union_le _ _)
    have h10 : #(Symp.support e ∩ γ) ≤ #(Φ ∩ γ) := card_le_card (inter_subset_inter_right he)
    have h11 := card_pos.2 (hE.nonempty γ hγ)
    omega

end ClusterDecoding
