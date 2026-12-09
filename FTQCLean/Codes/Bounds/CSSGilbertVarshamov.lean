/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
/-!
# The Gilbert-Varshamov bound for CSS codes

There is a CSS code with an `X`-check code `C_X` of dimension `a`, a `Z`-check code `C_Z` of
dimension `b` (so `k = n - a - b` logical qubits) and distance at least `d`, as soon as

`(V - 1) ((2^(n - b) - 1) + (2^(n - a) - 1)) < 2^n - 1`, with `V = ∑_{j < d} (n choose j)`.

In particular `V (2^(n - a) + 2^(n - b)) ≤ 2^n` suffices; for `a = b` this is the CSS form
`k / n ≥ 1 - 2 H₂(d / n)` of the bound.

The proof averages over all pairs `A ≤ D` of linear codes with `dim A = a` and
`dim D = n - b`, taking `C_X = A` and `C_Z = D^⊥`. A nonzero word `v` is a bad `X`-type logical
operator only if `v ∈ D`, and a bad `Z`-type logical operator only if `v ∈ A^⊥`. The general
linear group acts transitively on the nonzero words and on the pairs, so every nonzero word lies
in `D` for the same fraction `(q^(n - b) - 1) / (q^n - 1)` of the pairs; the duality
`(A, D) ↦ (D^⊥, A^⊥)` turns the second condition into the first. The counting part holds over
every finite field.

Source: A. R. Calderbank and P. W. Shor, *Good quantum error-correcting codes exist*, Phys.
Rev. A 54 (1996), 1098-1105, Section IV; A. M. Steane, *Multiple-particle interference and
quantum error correction*, Proc. R. Soc. Lond. A 452 (1996), 2551-2577; Nielsen-Chuang,
Section 10.4.2 (the Gilbert-Varshamov bound for CSS codes, eq. (10.79)).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/css>

## Main statements

* `LinearCode.exists_linearEquiv_apply_eq`: the general linear group is transitive on nonzero
  vectors.
* `LinearCode.exists_le_avoiding`: the averaging argument over pairs `A ≤ D`, over any finite
  field.
* `CSSCode.exists_distGE_of_gilbertVarshamov`, `CSSCode.exists_distGE_of_gilbertVarshamov'`:
  the CSS Gilbert-Varshamov bound.
-/

open Finset Module

namespace LinearCode

/-- **The general linear group is transitive on nonzero vectors**: two nonzero vectors of a
finite-dimensional vector space are exchanged by a linear automorphism. -/
theorem exists_linearEquiv_apply_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ f : V ≃ₗ[K] V, f v = w := by
  classical
  have hsv : LinearIndepOn K id ({v} : Set V) := (linearIndepOn_singleton_iff K).2 hv
  have hsw : LinearIndepOn K id ({w} : Set V) := (linearIndepOn_singleton_iff K).2 hw
  let bv := Module.Basis.extend hsv
  let bw := Module.Basis.extend hsw
  have hv' : v ∈ hsv.extend (Set.subset_univ _) :=
    Module.Basis.subset_extend hsv (Set.mem_singleton v)
  have hw' : w ∈ hsw.extend (Set.subset_univ _) :=
    Module.Basis.subset_extend hsw (Set.mem_singleton w)
  have : Finite (hsv.extend (Set.subset_univ _)) := Module.Finite.finite_basis bv
  have : Finite (hsw.extend (Set.subset_univ _)) := Module.Finite.finite_basis bw
  obtain ⟨e₀⟩ := Finite.card_eq.1
    ((Module.finrank_eq_nat_card_basis bv).symm.trans (Module.finrank_eq_nat_card_basis bw))
  let e := e₀.trans (Equiv.swap (e₀ ⟨v, hv'⟩) ⟨w, hw'⟩)
  refine ⟨bv.equiv bw e, ?_⟩
  have h2 : bv.equiv bw e (bv ⟨v, hv'⟩) = w := by
    rw [Module.Basis.equiv_apply]
    simp [bw, e]
  simpa [bv] using h2

variable {K : Type*} [Field K] [Fintype K] {ι : Type*} [Fintype ι]

open Classical in
/-- A subspace of `K^ι` has `q ^ dim` elements. -/
theorem card_filter_mem (W : Submodule K (ι → K)) :
    #(univ.filter fun v : ι → K => v ∈ W) = Fintype.card K ^ finrank K W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]

open Classical in
/-- The nonzero vectors of a subspace of `K^ι` number `q ^ dim - 1`. -/
theorem card_filter_ne_zero_mem (W : Submodule K (ι → K)) :
    #((univ.erase (0 : ι → K)).filter fun v => v ∈ W) = Fintype.card K ^ finrank K W - 1 := by
  rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, W.zero_mem⟩),
    card_filter_mem]

open Classical in
/-- **Double counting under a transitive action**: if every `x ∈ ℐ` contains `c` nonzero
vectors and every nonzero vector lies in the same number of `x ∈ ℐ`, then that number times
`q^n - 1` is `#ℐ * c`. -/
theorem card_filter_mul_eq_of_forall {X : Type*} (ℐ : Finset X)
    (P : (ι → K) → X → Prop) [∀ v x, Decidable (P v x)] (c : ℕ)
    (hfib : ∀ x ∈ ℐ, #((univ.erase (0 : ι → K)).filter fun v => P v x) = c)
    (hinv : ∀ v w : ι → K, v ≠ 0 → w ≠ 0 → #(ℐ.filter (P v)) = #(ℐ.filter (P w)))
    {v₀ : ι → K} (hv₀ : v₀ ≠ 0) :
    #(ℐ.filter (P v₀)) * (Fintype.card K ^ Fintype.card ι - 1) = #ℐ * c := by
  have hNZ : #(univ.erase (0 : ι → K)) = Fintype.card K ^ Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun]
  rw [← hNZ]
  calc #(ℐ.filter (P v₀)) * #(univ.erase (0 : ι → K))
      = ∑ _v ∈ univ.erase (0 : ι → K), #(ℐ.filter (P v₀)) := by rw [sum_const, smul_eq_mul,
          mul_comm]
    _ = ∑ v ∈ univ.erase (0 : ι → K), #(ℐ.filter (P v)) :=
        sum_congr rfl fun v hv => hinv v₀ v hv₀ (mem_erase.1 hv).1
    _ = ∑ v ∈ univ.erase (0 : ι → K), ∑ x ∈ ℐ, if P v x then 1 else 0 :=
        sum_congr rfl fun _ _ => by rw [card_filter]
    _ = ∑ x ∈ ℐ, ∑ v ∈ univ.erase (0 : ι → K), if P v x then 1 else 0 := sum_comm
    _ = ∑ x ∈ ℐ, c := sum_congr rfl fun x hx => by rw [← card_filter, hfib x hx]
    _ = #ℐ * c := by rw [sum_const, smul_eq_mul]

omit [Fintype K] in
/-- For every `a ≤ m ≤ n` there are linear codes `A ≤ D` of dimensions `a` and `m`: coordinate
subspaces. -/
theorem exists_le_finrank_eq {a m : ℕ} (ham : a ≤ m) (hm : m ≤ Fintype.card ι) :
    ∃ A D : LinearCode K ι, A ≤ D ∧ finrank K A = a ∧ finrank K D = m := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let u : Fin m → ι → K := fun j => Pi.single (e (Fin.castLE hm j)) 1
  have hu : LinearIndependent K u :=
    (Pi.basisFun K ι).linearIndependent.comp _
      (e.injective.comp (Fin.castLE_injective hm))
  refine ⟨Submodule.span K (Set.range (u ∘ Fin.castLE ham)), Submodule.span K (Set.range u),
    Submodule.span_mono (Set.range_comp_subset_range _ _), ?_, ?_⟩
  · rw [finrank_span_eq_card (hu.comp _ (Fin.castLE_injective ham)), Fintype.card_fin]
  · rw [finrank_span_eq_card hu, Fintype.card_fin]

/-- The pairs `A ≤ D` of linear codes of dimensions `a` and `m`. -/
noncomputable def pairs (K ι : Type*) [Field K] [Fintype K] [Fintype ι] (a m : ℕ) :
    Finset (LinearCode K ι × LinearCode K ι) :=
  have : Finite (LinearCode K ι) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype (LinearCode K ι × LinearCode K ι) := Fintype.ofFinite _
  open Classical in univ.filter fun p => p.1 ≤ p.2 ∧ finrank K p.1 = a ∧ finrank K p.2 = m

theorem mem_pairs {a m : ℕ} {p : LinearCode K ι × LinearCode K ι} :
    p ∈ pairs K ι a m ↔ p.1 ≤ p.2 ∧ finrank K p.1 = a ∧ finrank K p.2 = m := by
  simp [pairs]

open Classical in
/-- Every nonzero vector lies in the larger code of the same number of pairs. -/
theorem card_filter_pairs_mem_eq (a m : ℕ) {v w : ι → K} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    #((pairs K ι a m).filter fun p => v ∈ p.2) = #((pairs K ι a m).filter fun p => w ∈ p.2) := by
  obtain ⟨f, hf⟩ := exists_linearEquiv_apply_eq (K := K) hv hw
  refine card_nbij' (fun p => (p.1.map f.toLinearMap, p.2.map f.toLinearMap))
    (fun p => (p.1.map f.symm.toLinearMap, p.2.map f.symm.toLinearMap)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pairs] at hp ⊢
    refine ⟨⟨Submodule.map_mono hp.1.1, by rw [LinearEquiv.finrank_map_eq, hp.1.2.1],
      by rw [LinearEquiv.finrank_map_eq, hp.1.2.2]⟩, ?_⟩
    rw [← hf]
    exact Submodule.mem_map_of_mem hp.2
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pairs] at hp ⊢
    refine ⟨⟨Submodule.map_mono hp.1.1, by rw [LinearEquiv.finrank_map_eq, hp.1.2.1],
      by rw [LinearEquiv.finrank_map_eq, hp.1.2.2]⟩, ?_⟩
    have : f.symm w = v := by rw [← hf, f.symm_apply_apply]
    rw [← this]
    exact Submodule.mem_map_of_mem hp.2
  · intro p _
    ext x <;> simp
  · intro p _
    ext x <;> simp

open Classical in
/-- A nonzero vector lies in the larger code of a fraction `(q^m - 1) / (q^n - 1)` of the
pairs. -/
theorem card_filter_pairs_mem_mul (a m : ℕ) {v : ι → K} (hv : v ≠ 0) :
    #((pairs K ι a m).filter fun p => v ∈ p.2) * (Fintype.card K ^ Fintype.card ι - 1) =
      #(pairs K ι a m) * (Fintype.card K ^ m - 1) := by
  classical
  refine card_filter_mul_eq_of_forall _
    (fun (v : ι → K) (p : LinearCode K ι × LinearCode K ι) => v ∈ p.2) _ (fun p hp => ?_)
    (fun v w hv hw => card_filter_pairs_mem_eq a m hv hw) hv
  rw [card_filter_ne_zero_mem, (mem_pairs.1 hp).2.2]

open Classical in
/-- The duality `(A, D) ↦ (D^⊥, A^⊥)` exchanges the pairs of dimensions `(a, m)` and
`(n - m, n - a)`, and membership in `A^⊥` with membership in the larger code. -/
theorem card_filter_pairs_mem_dual {a m : ℕ} (ham : a ≤ m)
    (hm : m ≤ Fintype.card ι) (v : ι → K) :
    #((pairs K ι a m).filter fun p => v ∈ p.1.dual) =
      #((pairs K ι (Fintype.card ι - m) (Fintype.card ι - a)).filter fun p => v ∈ p.2) := by
  refine card_nbij' (fun p => (p.2.dual, p.1.dual)) (fun p => (p.2.dual, p.1.dual))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pairs] at hp ⊢
    have h1 := finrank_dual_add_finrank p.1
    have h2 := finrank_dual_add_finrank p.2
    exact ⟨⟨dual_anti hp.1.1, by omega, by omega⟩, hp.2⟩
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pairs] at hp ⊢
    have h1 := finrank_dual_add_finrank p.1
    have h2 := finrank_dual_add_finrank p.2
    refine ⟨⟨dual_anti hp.1.1, by omega, by omega⟩, ?_⟩
    simpa [dual_dual] using hp.2
  · intro p _
    simp [dual_dual]
  · intro p _
    simp [dual_dual]

open Classical in
/-- **The averaging argument of the CSS Gilbert-Varshamov bound**, over any finite field: let
`E` be a set of nonzero vectors with `|E| ((q^m - 1) + (q^(n - a) - 1)) < q^n - 1`. Some pair
`A ≤ D` of linear codes of dimensions `a ≤ m ≤ n` has no vector of `E` in `D` and none in
`A^⊥`. -/
theorem exists_le_avoiding {a m : ℕ} (ham : a ≤ m) (hm : m ≤ Fintype.card ι)
    (E : Finset (ι → K)) (hE : ∀ v ∈ E, v ≠ 0)
    (hcard : #E * ((Fintype.card K ^ m - 1) + (Fintype.card K ^ (Fintype.card ι - a) - 1)) <
      Fintype.card K ^ Fintype.card ι - 1) :
    ∃ A D : LinearCode K ι, A ≤ D ∧ finrank K A = a ∧ finrank K D = m ∧
      (∀ v ∈ E, v ∉ D) ∧ ∀ v ∈ E, v ∉ A.dual := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card K
  set ℐ := pairs K ι a m
  have hℐ : 0 < #ℐ := by
    obtain ⟨A, D, h1, h2, h3⟩ := exists_le_finrank_eq (K := K) ham hm
    exact card_pos.2 ⟨(A, D), mem_pairs.2 ⟨h1, h2, h3⟩⟩
  have hℐ' : #ℐ = #(pairs K ι (n - m) (n - a)) := by
    have := card_filter_pairs_mem_dual (K := K) ham hm 0
    simpa using this
  rcases E.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀E⟩
  · obtain ⟨p, hp⟩ := card_pos.1 hℐ
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
    exact ⟨p.1, p.2, h1, h2, h3, by simp, by simp⟩
  have hv₀ := hE v₀ hv₀E
  let badX : (ι → K) → Finset (LinearCode K ι × LinearCode K ι) :=
    fun v => ℐ.filter fun p => v ∈ p.2
  let badZ : (ι → K) → Finset (LinearCode K ι × LinearCode K ι) :=
    fun v => ℐ.filter fun p => v ∈ p.1.dual
  have hX : ∀ v ∈ E, #(badX v) * (q ^ n - 1) = #ℐ * (q ^ m - 1) := fun v hv =>
    card_filter_pairs_mem_mul a m (hE v hv)
  have hZ : ∀ v ∈ E, #(badZ v) * (q ^ n - 1) = #ℐ * (q ^ (n - a) - 1) := by
    intro v hv
    have h1 := card_filter_pairs_mem_mul (K := K) (ι := ι) (n - m) (n - a) (hE v hv)
    have h2 := card_filter_pairs_mem_dual (K := K) ham hm v
    change #(ℐ.filter fun p => v ∈ p.1.dual) * _ = _
    rw [h2, h1, ← hℐ']
  let Bad := E.biUnion fun v => badX v ∪ badZ v
  have hBad : #Bad * (q ^ n - 1) ≤ #E * (#ℐ * ((q ^ m - 1) + (q ^ (n - a) - 1))) :=
    calc #Bad * (q ^ n - 1) ≤ (∑ v ∈ E, (#(badX v) + #(badZ v))) * (q ^ n - 1) := by
          refine Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun v _ => ?_))
          exact card_union_le _ _
      _ = ∑ v ∈ E, (#(badX v) * (q ^ n - 1) + #(badZ v) * (q ^ n - 1)) := by
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => add_mul _ _ _
      _ = ∑ _v ∈ E, #ℐ * ((q ^ m - 1) + (q ^ (n - a) - 1)) :=
          sum_congr rfl fun v hv => by rw [hX v hv, hZ v hv, mul_add]
      _ = #E * (#ℐ * ((q ^ m - 1) + (q ^ (n - a) - 1))) := by rw [sum_const, smul_eq_mul]
  have hlt : #Bad < #ℐ := by
    refine Nat.lt_of_mul_lt_mul_right (a := q ^ n - 1) (hBad.trans_lt ?_)
    calc #E * (#ℐ * ((q ^ m - 1) + (q ^ (n - a) - 1)))
        = #ℐ * (#E * ((q ^ m - 1) + (q ^ (n - a) - 1))) := by ring
      _ < #ℐ * (q ^ n - 1) := Nat.mul_lt_mul_of_pos_left hcard hℐ
  obtain ⟨p, hpℐ, hpBad⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hpℐ
  refine ⟨p.1, p.2, h1, h2, h3, fun v hv hvD => ?_, fun v hv hvA => ?_⟩
  · exact hpBad (mem_biUnion.2 ⟨v, hv, mem_union_left _ (mem_filter.2 ⟨hpℐ, hvD⟩)⟩)
  · exact hpBad (mem_biUnion.2 ⟨v, hv, mem_union_right _ (mem_filter.2 ⟨hpℐ, hvA⟩)⟩)

end LinearCode

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- **The Gilbert-Varshamov bound for CSS codes** (Calderbank-Shor 1996, Section IV; Steane
1996; Nielsen-Chuang, Section 10.4.2): if `a + b ≤ n` and
`(V - 1) ((2^(n - b) - 1) + (2^(n - a) - 1)) < 2^n - 1` with `V = ∑_{j < d} (n choose j)`,
there is a CSS code on `n` qubits with `dim C_X = a`, `dim C_Z = b`, hence `n - a - b` logical
qubits, and distance at least `d`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/css> -/
theorem exists_distGE_of_gilbertVarshamov {a b d : ℕ} (hab : a + b ≤ Fintype.card ι)
    (h : ((∑ j ∈ range d, (Fintype.card ι).choose j) - 1) *
        ((2 ^ (Fintype.card ι - b) - 1) + (2 ^ (Fintype.card ι - a) - 1)) <
      2 ^ Fintype.card ι - 1) :
    ∃ C : CSSCode ι, finrank F2 C.C_X = a ∧ finrank F2 C.C_Z = b ∧
      C.toStabCode.numLogical + a + b = Fintype.card ι ∧ C.toStabCode.DistGE d := by
  classical
  set n := Fintype.card ι
  let E : Finset (ι → F2) := univ.filter fun v => v ≠ 0 ∧ hammingNorm v < d
  have hE : #E ≤ (∑ j ∈ range d, n.choose j) - 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [E]
    have hball := card_hammingDist_le (0 : ι → F2) (d - 1)
    simp only [hammingDist_zero_left, ZMod.card, show (2 : ℕ) - 1 = 1 from rfl,
      hammingBallCard, one_pow, one_mul, Nat.sub_add_cancel hd] at hball
    rw [← hball]
    have hsub : E ⊆ (univ.filter fun v : ι → F2 => hammingNorm v ≤ d - 1).erase 0 := by
      intro v hv
      simp only [E, mem_filter, mem_univ, true_and] at hv
      exact mem_erase.2 ⟨hv.1, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
    refine (card_le_card hsub).trans_eq ?_
    rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, by simp⟩)]
  obtain ⟨A, D, hAD, hA, hD, hXD, hZA⟩ := LinearCode.exists_le_avoiding (K := F2) (a := a)
    (m := n - b) (by omega) (Nat.sub_le n b) E (fun v hv => (mem_filter.1 hv).2.1)
    (by
      rw [ZMod.card]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hE) h)
  have hDd := LinearCode.finrank_dual_add_finrank D
  refine ⟨⟨A, D.dual, by rwa [LinearCode.dual_dual]⟩, hA, by simp only; omega, ?_, ?_⟩
  · have := numLogical_toStabCode_add ⟨A, D.dual, by rwa [LinearCode.dual_dual]⟩
    simp only at this
    omega
  · rw [distGE_toStabCode_iff]
    refine ⟨fun x hx hw => ?_, fun z hz hw => ?_⟩
    · simp only [LinearCode.dual_dual] at hx
      by_contra hxA
      have hx0 : x ≠ 0 := fun h0 => hxA (h0 ▸ A.zero_mem)
      exact hXD x (mem_filter.2 ⟨mem_univ _, hx0, hw⟩) hx
    · by_contra hzD
      have hz0 : z ≠ 0 := fun h0 => hzD (h0 ▸ Submodule.zero_mem _)
      exact hZA z (mem_filter.2 ⟨mem_univ _, hz0, hw⟩) hz

/-- **The Gilbert-Varshamov bound for CSS codes**, simplified: if `a + b ≤ n` and
`V (2^(n - a) + 2^(n - b)) ≤ 2^n` with `V = ∑_{j < d} (n choose j)`, there is a CSS code with
`n - a - b` logical qubits and distance at least `d` (Nielsen-Chuang, Section 10.4.2). -/
theorem exists_distGE_of_gilbertVarshamov' {a b d : ℕ} (hab : a + b ≤ Fintype.card ι)
    (h : (∑ j ∈ range d, (Fintype.card ι).choose j) *
        (2 ^ (Fintype.card ι - a) + 2 ^ (Fintype.card ι - b)) ≤ 2 ^ Fintype.card ι) :
    ∃ C : CSSCode ι, C.toStabCode.numLogical + a + b = Fintype.card ι ∧
      C.toStabCode.DistGE d := by
  set n := Fintype.card ι
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨A, D, hAD, hA, hD⟩ := LinearCode.exists_le_finrank_eq (K := F2) (ι := ι)
      (a := a) (m := n - b) (by omega) (Nat.sub_le n b)
    have hDd := LinearCode.finrank_dual_add_finrank D
    let C : CSSCode ι := ⟨A, D.dual, by rwa [LinearCode.dual_dual]⟩
    have := numLogical_toStabCode_add C
    refine ⟨C, ?_, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    change _ + finrank F2 A + finrank F2 D.dual = _ at this
    omega
  have hV : 1 ≤ ∑ j ∈ range d, n.choose j :=
    le_trans (by simp) (single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hd))
  obtain ⟨C, -, -, hk, hdC⟩ := exists_distGE_of_gilbertVarshamov (d := d) hab (by
    have hX : 1 ≤ 2 ^ (n - a) := Nat.one_le_two_pow
    have hY : 1 ≤ 2 ^ (n - b) := Nat.one_le_two_pow
    generalize ∑ j ∈ range d, n.choose j = V at h hV ⊢
    generalize 2 ^ (n - a) = X at h hX ⊢
    generalize 2 ^ (n - b) = Y at h hY ⊢
    obtain ⟨W, rfl⟩ := Nat.exists_eq_add_of_le' hV
    obtain ⟨X', rfl⟩ := Nat.exists_eq_add_of_le' hX
    obtain ⟨Y', rfl⟩ := Nat.exists_eq_add_of_le' hY
    simp only [Nat.add_sub_cancel]
    have : W * (Y' + X') + 2 ≤ 2 ^ n := le_trans (by nlinarith) h
    have hn : 2 ^ n = 2 ^ Fintype.card ι := rfl
    omega)
  exact ⟨C, hk, hdC⟩

end CSSCode
