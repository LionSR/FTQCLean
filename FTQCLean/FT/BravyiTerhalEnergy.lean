/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.BravyiPoulinTerhalD

/-!
# No self-correction in two dimensions: the Bravyi–Terhal energy barrier

The *energy* of a Pauli error `v` for a generating set `G` of a stabilizer code is the number of
generators it anticommutes with (`BravyiKoenig.GridD.energy`): the energy of the error in the
stabilizer Hamiltonian `H = -∑_{g ∈ G} g`. A quantum memory is self-correcting when every
nontrivial logical operator can only be reached from the identity through errors of large
energy.

**Theorem** (Bravyi–Terhal). Let `S` be a stabilizer code on `Fin D → Fin L` (`D ≥ 2`) with a
finite generating set `G` of elements of `ℓ^∞`-diameter less than `r`, every qubit in at most
`w` generators, encoding at least one qubit. Then there is a nontrivial logical operator `v`
supported on a slab of thickness `r` and such that sweeping it in row by row, every intermediate
error `v|_R` (for `R` containing the rows `< t` and contained in the rows `≤ t`) has energy at
most `w r² L^(D - 2)`. For `D = 2` this bound `w r²` does not grow with the system size, so
two-dimensional stabilizer codes are not self-correcting.

## Proof

* **A logical operator on a slab** (`BravyiKoenig.GridD.exists_logical_on_slab`). The unions of
  the even and of the odd slabs of thickness `r` cover the grid and cannot both be correctable,
  as `k ≥ 1`. A nontrivial logical operator supported on separated slabs splits into pieces on
  the individual slabs, each commuting with every generator (a generator meets at most one
  slab); one piece is a nontrivial logical operator.
* **The sweep** (`BravyiKoenig.GridD.energy_restrict_le`). Since `v` commutes with every
  generator `g`, if `g` anticommutes with `v|_R` it also anticommutes with `v|_(Rᶜ)`, so `g` meets
  the slab both in `R` and outside `R`: it meets the slab in one of the `r` rows below the front,
  a box of at most `r² L^(D - 2)` qubits, each in at most `w` generators.

Source: S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum
memory based on stabilizer codes*, New J. Phys. 11, 043029 (2009), arXiv:0810.1983.
-/

open Finset LocalCode

namespace BravyiKoenig

namespace GridD

variable {D L : ℕ}

/-- The energy of a Pauli error `v` for the generating set `G`: the number of generators that
anticommute with it. -/
noncomputable def energy (G : Finset (Pauli (Fin D → Fin L))) (v : Symp (Fin D → Fin L) F2) : ℕ :=
  (G.filter fun g => Symp.form g.toSymp v ≠ 0).card

theorem restrict_add_restrict_compl (s : Finset (Fin D → Fin L)) (v : Symp (Fin D → Fin L) F2) :
    Symp.restrict (s : Set (Fin D → Fin L)) v +
      Symp.restrict ((sᶜ : Finset (Fin D → Fin L)) : Set (Fin D → Fin L)) v = v := by
  funext j
  cases j with
  | inl i => by_cases hi : i ∈ s <;> simp [hi]
  | inr i => by_cases hi : i ∈ s <;> simp [hi]

theorem restrict_mem_supported_inter {s t : Finset (Fin D → Fin L)} {v : Symp (Fin D → Fin L) F2}
    (hv : v ∈ Symp.supported (t : Set (Fin D → Fin L))) :
    Symp.restrict (s : Set (Fin D → Fin L)) v ∈ Symp.supported ((s ∩ t : Finset _) : Set _) := by
  intro i hi
  by_cases his : i ∈ s
  · have hit : i ∉ (t : Set _) := fun h => hi (by simp [his, Finset.mem_coe.mp h])
    obtain ⟨h1, h2⟩ := hv i hit
    simp [his, h1, h2]
  · simp [his]

/-- If a generator does not meet the support region of `u`, it commutes with `u`. -/
theorem form_eq_zero_of_disjoint' {g : Pauli (Fin D → Fin L)} {u : Symp (Fin D → Fin L) F2}
    {s : Finset (Fin D → Fin L)} (hu : u ∈ Symp.supported (s : Set (Fin D → Fin L)))
    (hgs : Disjoint g.support s) : Symp.form g.toSymp u = 0 :=
  Symp.form_eq_zero_of_disjoint (s := (g.support : Set _)) (t := (s : Set _))
    (Finset.disjoint_coe.2 hgs) (Symp.mem_supported_iff.2 subset_rfl) hu

variable {S : StabCode (Fin D → Fin L)} {r w : ℕ}

/-- **The sweep.** Let `v` be supported on the slab `[a, a + r)` in the first coordinate and
commute with every generator. For every set `R` containing the points with second coordinate
`< t` and contained in those with second coordinate `≤ t`, the error `v|_R` anticommutes with at
most `w r² L^(D - 2)` generators. -/
theorem energy_restrict_le (hD : 2 ≤ D) (G : Finset (Pauli (Fin D → Fin L)))
    (hdiam : ∀ g ∈ G, ∀ p ∈ g.support, ∀ q ∈ g.support, gridDist p q < r)
    (hdeg : ∀ q, (G.filter fun g => q ∈ g.support).card ≤ w) {a : ℕ}
    {v : Symp (Fin D → Fin L) F2}
    (hv : v ∈ Symp.supported ((slab (Nat.one_le_of_lt hD) L a r : Finset _) : Set (Fin D → Fin L)))
    (hvG : ∀ g ∈ G, Symp.form g.toSymp v = 0) (t : ℕ) (R : Finset (Fin D → Fin L))
    (hR₁ : ∀ p, (p ⟨1, hD⟩).val < t → p ∈ R) (hR₂ : ∀ p ∈ R, (p ⟨1, hD⟩).val ≤ t) :
    energy G (Symp.restrict (R : Set (Fin D → Fin L)) v) ≤ w * (r * r * L ^ (D - 2)) := by
  have hD1 : 1 ≤ D := by omega
  set i0 : Fin D := ⟨0, hD1⟩
  set i1 : Fin D := ⟨1, hD⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set Sl := slab hD1 L a r
  -- the box of points of the slab in the `r` rows up to the front
  set B : Finset (Fin D → Fin L) := Fintype.piFinset fun k =>
    if k = i0 then ivl L a (a + r) else if k = i1 then ivl L (t + 1 - r) (t + 1) else Finset.univ
  have hcardB : B.card ≤ r * r * L ^ (D - 2) := by
    refine card_piFinset_le_two _ h01 ?_ ?_ fun k hk0 hk1 => ?_
    · simp only [ite_true]
      exact (card_ivl_le _ _).trans (by omega)
    · simp only [h01.symm, ite_false, ite_true]
      exact (card_ivl_le _ _).trans (by omega)
    · simp only [hk0, hk1, ite_false, Finset.card_univ, Fintype.card_fin, le_refl]
  -- every anticommuting generator meets the box
  have hmeet : ∀ g ∈ G, Symp.form g.toSymp (Symp.restrict (R : Set _) v) ≠ 0 →
      ∃ q ∈ B, q ∈ g.support := by
    intro g hg hne
    have hsplit := restrict_add_restrict_compl R v
    have hu := restrict_mem_supported_inter (s := R) hv
    have hu' := restrict_mem_supported_inter (s := Rᶜ) hv
    have hne' : Symp.form g.toSymp (Symp.restrict ((Rᶜ : Finset _) : Set _) v) ≠ 0 := by
      intro h0
      apply hne
      have := hvG g hg
      rw [← hsplit, map_add, h0, add_zero] at this
      exact this
    obtain ⟨q1, hq1g, hq1⟩ := Finset.not_disjoint_iff.mp fun hdis =>
      hne (form_eq_zero_of_disjoint' hu hdis)
    obtain ⟨q2, hq2g, hq2⟩ := Finset.not_disjoint_iff.mp fun hdis =>
      hne' (form_eq_zero_of_disjoint' hu' hdis)
    rw [Finset.mem_inter] at hq1 hq2
    have hq1R := hR₂ q1 hq1.1
    have hq2R : t ≤ (q2 i1).val := by
      by_contra h
      exact (Finset.mem_compl.mp hq2.1) (hR₁ q2 (by omega))
    have hd := (ad_le_gridDist q1 q2 i1).trans_lt (hdiam g hg q1 hq1g q2 hq2g)
    refine ⟨q1, ?_, hq1g⟩
    rw [Fintype.mem_piFinset]
    intro k
    by_cases hk0 : k = i0
    · subst hk0
      simp only [ite_true, mem_ivl]
      exact mem_slab.mp hq1.2
    · by_cases hk1 : k = i1
      · subst hk1
        simp only [h01.symm, ite_false, ite_true, mem_ivl]
        unfold ad at hd
        omega
      · simp only [hk0, hk1, ite_false, Finset.mem_univ]
  calc energy G (Symp.restrict (R : Set _) v)
      ≤ (B.biUnion fun q => G.filter fun g => q ∈ g.support).card := by
        refine Finset.card_le_card fun g hg => ?_
        obtain ⟨hgG, hne⟩ := Finset.mem_filter.mp hg
        obtain ⟨q, hqB, hqg⟩ := hmeet g hgG hne
        exact Finset.mem_biUnion.mpr ⟨q, hqB, Finset.mem_filter.mpr ⟨hgG, hqg⟩⟩
    _ ≤ ∑ q ∈ B, (G.filter fun g => q ∈ g.support).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ B, w := Finset.sum_le_sum fun q _ => hdeg q
    _ = B.card * w := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ w * (r * r * L ^ (D - 2)) := by rw [mul_comm]; exact Nat.mul_le_mul_left w hcardB

/-- **A nontrivial logical operator on a slab.** A range-`r` local code on `Fin D → Fin L`
encoding at least one qubit has a nontrivial logical operator supported on a single slab of
thickness `r` in the first coordinate. -/
theorem exists_logical_on_slab (hD : 1 ≤ D) (G : Set (Pauli (Fin D → Fin L)))
    (hG : Subgroup.closure G = S.toSubgroup)
    (hdiam : ∀ g ∈ G, ∀ p ∈ g.support, ∀ q ∈ g.support, gridDist p q < r) (hr : 1 ≤ r)
    (hk : 0 < S.numLogical) :
    ∃ a, ∃ v ∈ Symp.dual S.hat, v ∉ S.hat ∧
      v ∈ Symp.supported ((slab hD L a r : Finset _) : Set (Fin D → Fin L)) := by
  have hloc : LocalCode.IsLocal gridDist r S := ⟨G, hG, hdiam⟩
  -- the even and the odd slabs
  set F : ℕ → ℕ → Finset (Fin D → Fin L) := fun o j => slab hD L ((2 * j + o) * r) r
  have hsep : ∀ (o : ℕ), o ≤ 1 → ∀ j ∈ Finset.range L, ∀ j' ∈ Finset.range L, j ≠ j' →
      IsSeparated gridDist r (F o j) (F o j') := by
    intro o ho j _ j' _ hjj p hp q hq
    rw [mem_slab] at hp hq
    refine le_gridDist_of_coord ⟨0, hD⟩ ?_
    unfold ad
    rcases Nat.lt_or_gt_of_ne hjj with h | h
    · have := Nat.mul_le_mul_right r (show 2 * j + o + 2 ≤ 2 * j' + o by omega)
      rw [add_mul] at this
      omega
    · have := Nat.mul_le_mul_right r (show 2 * j' + o + 2 ≤ 2 * j + o by omega)
      rw [add_mul] at this
      omega
  have hcover : ∀ p : Fin D → Fin L,
      p ∈ (Finset.range L).biUnion (F 0) ∨ p ∈ (Finset.range L).biUnion (F 1) := by
    intro p
    set x := (p ⟨0, hD⟩).val
    have e1 := Nat.lt_div_mul_add (a := x) (by omega : 0 < r)
    have e2 := Nat.div_mul_le_self x r
    have hxL : x / r < L := lt_of_le_of_lt (Nat.div_le_self _ _) (p ⟨0, hD⟩).isLt
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (x / r)
    · left
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), mem_slab.mpr ?_⟩
      rw [add_zero, ← hm]
      omega
    · right
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), mem_slab.mpr ?_⟩
      rw [← hm]
      omega
  -- one of the two unions is not correctable
  obtain ⟨o, ho, hnot⟩ : ∃ o, o ≤ 1 ∧ ¬ S.CorrectsErasure ((Finset.range L).biUnion (F o)) := by
    by_contra h
    push Not at h
    have := BPT.numLogical_eq_zero_of_correctsErasure_union (h 0 (by omega)) (h 1 le_rfl) hcover
    omega
  rw [StabCode.correctsErasure_iff_symp] at hnot
  obtain ⟨v, hv, hvS⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  obtain ⟨hvD, hvA⟩ := Submodule.mem_inf.mp hv
  -- split `v` into its pieces on the individual slabs
  set A := (Finset.range L).biUnion (F o)
  have hpiece : ∀ j ∈ Finset.range L,
      Symp.restrict ((F o j : Finset _) : Set (Fin D → Fin L)) v ∈ Symp.dual S.hat := by
    intro j hj
    refine mem_dual_hat_of_closure hG fun g hg => ?_
    by_cases hgj : Disjoint g.support (F o j)
    · exact form_eq_zero_of_disjoint' (Symp.restrict_mem_supported _ _) hgj
    · obtain ⟨q, hqg, hqj⟩ := Finset.not_disjoint_iff.mp hgj
      have hgS : g ∈ S := by
        rw [← StabCode.mem_toSubgroup, ← hG]
        exact Subgroup.subset_closure hg
      have h0 : Symp.form g.toSymp v = 0 := hvD g.toSymp (StabCode.toSymp_mem_hat hgS)
      -- the rest of `v` lives on the other slabs, which `g` does not meet
      have hrest : Symp.form g.toSymp
          (Symp.restrict (((F o j)ᶜ : Finset _) : Set (Fin D → Fin L)) v) = 0 := by
        refine form_eq_zero_of_disjoint' (s := A \ F o j) ?_ ?_
        · intro i hi
          by_cases hij : i ∈ F o j
          · simp [hij]
          · have hiA : i ∉ (A : Set _) := fun h => hi (by simp [Finset.mem_coe.mp h, hij])
            obtain ⟨h1, h2⟩ := hvA i hiA
            simp [hij, h1, h2]
        · rw [Finset.disjoint_left]
          intro p hpg hp
          obtain ⟨hpA, hpj⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨j', hj', hpj'⟩ := Finset.mem_biUnion.mp hpA
          have hjj : j ≠ j' := fun h => hpj (h ▸ hpj')
          have := hsep o ho j hj j' hj' hjj q hqj p hpj'
          have := hdiam g hg q hqg p hpg
          omega
      have hsplit := restrict_add_restrict_compl (F o j) v
      rw [← hsplit, map_add, hrest, add_zero] at h0
      exact h0
  have hsum : v =
      ∑ j ∈ Finset.range L, Symp.restrict ((F o j : Finset _) : Set (Fin D → Fin L)) v := by
    funext x
    rw [Finset.sum_apply]
    have key : ∀ i : Fin D → Fin L, (∀ j ∈ Finset.range L, i ∉ F o j) →
        v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 := fun i hi =>
      hvA i fun h => by
        obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h)
        exact hi j hj hij
    have huniq : ∀ i : Fin D → Fin L, ∀ j ∈ Finset.range L, i ∈ F o j →
        ∀ j' ∈ Finset.range L, j' ≠ j → i ∉ F o j' := by
      intro i j hj hij j' hj' hjj hij'
      have := hsep o ho j hj j' hj' hjj.symm i hij i hij'
      rw [gridDist_self] at this
      omega
    cases x with
    | inl i =>
      by_cases hi : ∃ j ∈ Finset.range L, i ∈ F o j
      · obtain ⟨j, hj, hij⟩ := hi
        rw [Finset.sum_eq_single j (fun j' hj' hjj => by
          simp [huniq i j hj hij j' hj' hjj]) (fun h => absurd hj h)]
        simp [hij]
      · push Not at hi
        rw [(key i hi).1]
        exact (Finset.sum_eq_zero fun j hj => by simp [hi j hj]).symm
    | inr i =>
      by_cases hi : ∃ j ∈ Finset.range L, i ∈ F o j
      · obtain ⟨j, hj, hij⟩ := hi
        rw [Finset.sum_eq_single j (fun j' hj' hjj => by
          simp [huniq i j hj hij j' hj' hjj]) (fun h => absurd hj h)]
        simp [hij]
      · push Not at hi
        rw [(key i hi).2]
        exact (Finset.sum_eq_zero fun j hj => by simp [hi j hj]).symm
  -- some piece is a nontrivial logical operator
  by_contra hall
  push Not at hall
  apply hvS
  rw [hsum]
  refine Submodule.sum_mem _ fun j hj => ?_
  by_contra hjS
  exact hall _ _ (hpiece j hj) hjS (Symp.restrict_mem_supported _ _)

/-- **Bravyi–Terhal: no self-correction.** A stabilizer code on `Fin D → Fin L` (`D ≥ 2`) with a
finite generating set of elements of diameter less than `r`, each qubit in at most `w`
generators, encoding at least one qubit, has a nontrivial logical operator `v` that is reached
from the identity by a row-by-row sweep through errors of energy at most `w r² L^(D - 2)`: for
every set `R` between the rows `< t` and the rows `≤ t`, the error `v|_R` has energy at most this
bound (and `v|_∅ = 0`, `v|_univ = v`). In two dimensions the energy barrier is at most `w r²`. -/
theorem exists_logical_low_energy (hD : 2 ≤ D) (G : Finset (Pauli (Fin D → Fin L)))
    (hG : Subgroup.closure (G : Set (Pauli (Fin D → Fin L))) = S.toSubgroup)
    (hdiam : ∀ g ∈ G, ∀ p ∈ g.support, ∀ q ∈ g.support, gridDist p q < r)
    (hdeg : ∀ q, (G.filter fun g => q ∈ g.support).card ≤ w) (hr : 1 ≤ r)
    (hk : 0 < S.numLogical) :
    ∃ v ∈ Symp.dual S.hat, v ∉ S.hat ∧
      ∀ (t : ℕ) (R : Finset (Fin D → Fin L)), (∀ p, (p ⟨1, hD⟩).val < t → p ∈ R) →
        (∀ p ∈ R, (p ⟨1, hD⟩).val ≤ t) →
        energy G (Symp.restrict (R : Set (Fin D → Fin L)) v) ≤ w * (r * r * L ^ (D - 2)) := by
  obtain ⟨a, v, hvD, hvS, hv⟩ :=
    exists_logical_on_slab (S := S) (r := r) (Nat.one_le_of_lt hD)
      (G : Set (Pauli (Fin D → Fin L))) hG
      (fun g hg => hdiam g (Finset.mem_coe.mp hg)) hr hk
  refine ⟨v, hvD, hvS, fun t R hR₁ hR₂ => energy_restrict_le hD G hdiam hdeg hv
    (fun g hg => ?_) t R hR₁ hR₂⟩
  have hgS : g ∈ S := by
    rw [← StabCode.mem_toSubgroup, ← hG]
    exact Subgroup.subset_closure hg
  exact hvD g.toSymp (StabCode.toSymp_mem_hat hgS)

/-! ### The sweep as a path of single-qubit moves -/

/-- The sweep key of a point: its second coordinate first, then its index in an enumeration of
the grid. Distinct points have distinct keys. -/
noncomputable def sweepKey (hD : 2 ≤ D) (p : Fin D → Fin L) : ℕ :=
  (p ⟨1, hD⟩).val * Fintype.card (Fin D → Fin L) + (Fintype.equivFin _ p).val

theorem sweepKey_injective (hD : 2 ≤ D) : Function.Injective (sweepKey (L := L) hD) := by
  intro p q h
  have hn := (Fintype.equivFin (Fin D → Fin L) p).isLt
  have hm := (Fintype.equivFin (Fin D → Fin L) q).isLt
  have h1 : sweepKey hD p % Fintype.card (Fin D → Fin L) = (Fintype.equivFin _ p).val := by
    rw [sweepKey, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  have h2 : sweepKey hD q % Fintype.card (Fin D → Fin L) = (Fintype.equivFin _ q).val := by
    rw [sweepKey, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  rw [h] at h1
  exact (Fintype.equivFin _).injective (Fin.ext (h1.symm.trans h2))

/-- The points swept in after `m` steps. -/
noncomputable def sweepSet (hD : 2 ≤ D) (m : ℕ) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun p => sweepKey hD p < m

theorem mem_sweepSet {hD : 2 ≤ D} {m : ℕ} {p : Fin D → Fin L} :
    p ∈ sweepSet hD m ↔ sweepKey hD p < m := by
  simp [sweepSet]

theorem sweepSet_zero (hD : 2 ≤ D) : sweepSet (L := L) hD 0 = ∅ := by
  ext p
  simp [mem_sweepSet]

theorem sweepSet_full (hD : 2 ≤ D) :
    sweepSet (L := L) hD (L * Fintype.card (Fin D → Fin L)) = Finset.univ := by
  ext p
  simp only [mem_sweepSet, Finset.mem_univ, iff_true, sweepKey]
  have hn := (Fintype.equivFin (Fin D → Fin L) p).isLt
  have hp := (p ⟨1, hD⟩).isLt
  have : ((p ⟨1, hD⟩).val + 1) * Fintype.card (Fin D → Fin L) ≤
      L * Fintype.card (Fin D → Fin L) := Nat.mul_le_mul_right _ hp
  rw [add_mul, one_mul] at this
  omega

theorem card_sweepSet_succ_sdiff_le (hD : 2 ≤ D) (m : ℕ) :
    (sweepSet (L := L) hD (m + 1) \ sweepSet hD m).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => sweepKey_injective hD ?_
  simp only [Finset.mem_sdiff, mem_sweepSet, not_lt] at hp hq
  omega

/-- The sweep sets lie between whole rows: after `m` steps, every point in a row below
`m / |grid|` is swept in, and every swept point lies in a row at most `m / |grid|`. -/
theorem sweepSet_rows (hD : 2 ≤ D) (m : ℕ) :
    (∀ p : Fin D → Fin L, (p ⟨1, hD⟩).val < m / Fintype.card (Fin D → Fin L) →
      p ∈ sweepSet hD m) ∧
    (∀ p ∈ sweepSet (L := L) hD m, (p ⟨1, hD⟩).val ≤ m / Fintype.card (Fin D → Fin L)) := by
  constructor
  · intro p hp
    rw [mem_sweepSet, sweepKey]
    have hn := (Fintype.equivFin (Fin D → Fin L) p).isLt
    have h1 : ((p ⟨1, hD⟩).val + 1) * Fintype.card (Fin D → Fin L) ≤
        m / Fintype.card (Fin D → Fin L) * Fintype.card (Fin D → Fin L) :=
      Nat.mul_le_mul_right _ hp
    have h2 := Nat.div_mul_le_self m (Fintype.card (Fin D → Fin L))
    rw [add_mul, one_mul] at h1
    omega
  · intro p hp
    rw [mem_sweepSet, sweepKey] at hp
    have hpos : 0 < Fintype.card (Fin D → Fin L) := Fintype.card_pos_iff.mpr ⟨p⟩
    rw [Nat.le_div_iff_mul_le hpos]
    omega

/-- **Bravyi–Terhal, as an energy barrier.** Under the hypotheses of
`exists_logical_low_energy`, there is a nontrivial logical operator `v` and a path
`e 0 = 0, e 1, …, e N = v` of Pauli errors, each step changing at most one qubit, along which
every error anticommutes with at most `w r² L^(D - 2)` generators. -/
theorem exists_logical_path_low_energy (hD : 2 ≤ D) (G : Finset (Pauli (Fin D → Fin L)))
    (hG : Subgroup.closure (G : Set (Pauli (Fin D → Fin L))) = S.toSubgroup)
    (hdiam : ∀ g ∈ G, ∀ p ∈ g.support, ∀ q ∈ g.support, gridDist p q < r)
    (hdeg : ∀ q, (G.filter fun g => q ∈ g.support).card ≤ w) (hr : 1 ≤ r)
    (hk : 0 < S.numLogical) :
    ∃ v ∈ Symp.dual S.hat, v ∉ S.hat ∧ ∃ (N : ℕ) (e : ℕ → Symp (Fin D → Fin L) F2),
      e 0 = 0 ∧ e N = v ∧
      (∀ m, ∃ s : Finset (Fin D → Fin L), s.card ≤ 1 ∧
        e (m + 1) - e m ∈ Symp.supported (s : Set (Fin D → Fin L))) ∧
      ∀ m, energy G (e m) ≤ w * (r * r * L ^ (D - 2)) := by
  obtain ⟨v, hvD, hvS, hv⟩ := exists_logical_low_energy hD G hG hdiam hdeg hr hk
  refine ⟨v, hvD, hvS, L * Fintype.card (Fin D → Fin L),
    fun m => Symp.restrict ((sweepSet (L := L) hD m : Finset _) : Set (Fin D → Fin L)) v,
    ?_, ?_,
    fun m => ⟨sweepSet hD (m + 1) \ sweepSet hD m, card_sweepSet_succ_sdiff_le hD m, ?_⟩,
    fun m => ?_⟩
  rotate_left 3
  · exact hv (m / Fintype.card (Fin D → Fin L)) (sweepSet hD m) (sweepSet_rows hD m).1
      (sweepSet_rows hD m).2
  · beta_reduce
    rw [sweepSet_zero]
    funext j
    cases j <;> simp
  · beta_reduce
    rw [sweepSet_full]
    funext j
    cases j <;> simp
  · intro i hi
    have hsub : ∀ {p}, p ∈ sweepSet (L := L) hD m → p ∈ sweepSet hD (m + 1) := fun hp =>
      mem_sweepSet.mpr (by have := mem_sweepSet.mp hp; omega)
    have hiff : i ∈ sweepSet hD (m + 1) ↔ i ∈ sweepSet hD m := by
      refine ⟨fun h => ?_, hsub⟩
      by_contra h'
      exact hi (by simp [h, h'])
    constructor <;> simp [hiff]

end GridD

end BravyiKoenig
