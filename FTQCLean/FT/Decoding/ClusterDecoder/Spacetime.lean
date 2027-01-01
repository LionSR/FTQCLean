/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ClusterDecoder.Topological
import FTQCLean.Stabilizer.ProductCodes.HGP.Gallager

/-!
# Cluster decoders with noisy syndrome measurement

A code with parity-check matrix `H` is measured in `T` rounds. Before round `t` every qubit may get
an error, and every syndrome bit of round `t` may be read wrongly; after the last round the qubits
are read out without error, which gives the syndrome once more. The detectors compare consecutive
syndromes (`spacetime H T`): a qubit error before round `t` flips the detectors `(t, c)` of its
checks `c`, and a measurement error of the check `c` in round `t` flips the detectors `(t, c)` and
`(t + 1, c)`. This is the phenomenological noise model. The cluster decoder of
`FTQCLean/FT/Decoding/ClusterDecoder/Threshold.lean` applies to this matrix, and the logical effect
of the residual error is that of the sum of its qubit errors over all rounds.

## Main results

* `spacetime_distance`: if every vector of the kernel of `H` of weight less than `d` is harmless,
  so is every vector of the kernel of the space-time matrix of weight less than `d`.
* `prob_spacetime_fail_le`: a failure bound for cluster decoding with noisy measurement, for every
  code with checks of weight at most `ρ` and qubits in at most `w` checks.
* `exists_hgp_spacetime`: a family of quantum LDPC codes of rate at least `1/5` (hypergraph products
  of Gallager codes) with checks of weight at most `12` and distance larger than any given `D`, on
  which cluster decoding of `T` rounds with noisy measurement fails with probability at most
  `T (N + M) / (e Δ) · r ^ k / (1 - r)` for every `k` with `(Δ + 1) ^ k ≤ D`, where `Δ = 168`.
  Since the distance grows like a power of `N`, the bound tends to zero for a fixed rate below a
  constant and `T` polynomial in `N`.

## What is not proved

The noise model is phenomenological, not a circuit: a syndrome-extraction circuit spreads one fault
of a gate to several qubits and checks. For such a circuit `prob_fail_le` applies to its detector
error model once its degrees and its fault distance are known; neither is formalized here. The
bivariate bicycle codes of the library are fixed codes, not a family with a proved growing distance,
and for them the condition `(Δ + 1) ^ k < d` already fails for `k = 1`.
-/

open Finset Matrix

namespace ClusterGrowth

variable {C Q : Type*} [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

/-- The detectors `(t, c)` for `t ≤ T`, and the faults: qubit errors before round `t < T` and
measurement errors in round `t < T`. -/
def spacetime (H : Matrix C Q F2) (T : ℕ) :
    Matrix (Fin (T + 1) × C) ((Fin T × Q) ⊕ (Fin T × C)) F2 :=
  fun d f => f.elim (fun a => if d.1.val = a.1.val then H d.2 a.2 else 0)
    fun a => if d.2 = a.2 ∧ (d.1.val = a.1.val ∨ d.1.val = a.1.val + 1) then 1 else 0

variable {H : Matrix C Q F2} {T : ℕ}

/-- The sum of the qubit errors over all rounds. -/
def dataSum (T : ℕ) (y : (Fin T × Q) ⊕ (Fin T × C) → F2) (q : Q) : F2 :=
  ∑ t, y (.inl (t, q))

/-- `dataSum` as a linear map. -/
def dataSumLin (T : ℕ) : ((Fin T × Q) ⊕ (Fin T × C) → F2) →ₗ[F2] (Q → F2) where
  toFun := dataSum T
  map_add' x y := funext fun q => by simp [dataSum, sum_add_distrib]
  map_smul' a x := funext fun q => by simp [dataSum, mul_sum]

/-- The harmless errors: their qubit errors add up to a harmless error of the code. -/
def harmless (T : ℕ) (S : Submodule F2 (Q → F2)) :
    Submodule F2 ((Fin T × Q) ⊕ (Fin T × C) → F2) :=
  S.comap (dataSumLin (C := C) T)

omit [DecidableEq Q] in
/-- Summing the detectors over all rounds gives the syndrome of the sum of the qubit errors. -/
theorem sum_spacetime_mulVec (y : (Fin T × Q) ⊕ (Fin T × C) → F2) (c : C) :
    ∑ t : Fin (T + 1), (spacetime H T *ᵥ y) (t, c) = (H *ᵥ dataSum T y) c := by
  simp only [mulVec, dotProduct, spacetime, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sum_add_distrib, ite_mul, zero_mul, one_mul]
  have h1 : ∑ t : Fin (T + 1), ∑ a : Fin T × Q, (if t.val = a.1.val then H c a.2 * y (.inl a)
      else 0) = ∑ q, H c q * dataSum T y q := by
    rw [sum_comm, Fintype.sum_prod_type]
    simp only [dataSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => ?_
    rw [sum_eq_single_of_mem (Fin.castSucc t) (mem_univ _) fun s _ hs => ?_]
    · simp
    · have : s.val ≠ t.val := fun h => hs (Fin.ext (by simpa using h))
      simp [this]
  have h2 : ∑ t : Fin (T + 1), ∑ a : Fin T × C,
      (if c = a.2 ∧ (t.val = a.1.val ∨ t.val = a.1.val + 1) then y (.inr a) else 0) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    by_cases hc : c = a.2
    · simp only [hc, true_and]
      rw [← sum_filter]
      have : (univ.filter fun t : Fin (T + 1) => t.val = a.1.val ∨ t.val = a.1.val + 1) =
          {Fin.castSucc a.1, Fin.succ a.1} := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_succ]
      rw [this, sum_pair (fun h => by simp [Fin.ext_iff] at h), F2.add_self]
    · simp [hc]
  rw [h1, h2, add_zero]

omit [DecidableEq C] [DecidableEq Q] in
theorem hammingNorm_dataSum_le (y : (Fin T × Q) ⊕ (Fin T × C) → F2) :
    hammingNorm (dataSum T y) ≤ hammingNorm y := by
  classical
  set A : Finset (Fin T × Q) := univ.filter fun a => y (.inl a) ≠ 0
  have h1 : (univ.filter fun q => dataSum T y q ≠ 0) ⊆ A.image Prod.snd := by
    intro q hq
    obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hq).2
    exact mem_image.2 ⟨(t, q), mem_filter.2 ⟨mem_univ _, ht⟩, rfl⟩
  have h2 : #A ≤ hammingNorm y := by
    unfold hammingNorm
    refine card_le_card_of_injOn Sum.inl (fun a ha => ?_) Sum.inl_injective.injOn
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩
  exact (card_le_card h1).trans (card_image_le.trans h2)

omit [DecidableEq Q] in
/-- **The distance of the space-time code.** If every vector of the kernel of `H` of weight less
than `d` lies in `S`, every vector of the kernel of the space-time matrix of weight less than `d` is
harmless. -/
theorem spacetime_distance {S : Submodule F2 (Q → F2)} {d : ℕ}
    (hd : ∀ x, H *ᵥ x = 0 → hammingNorm x < d → x ∈ S) (y : (Fin T × Q) ⊕ (Fin T × C) → F2)
    (hy : spacetime H T *ᵥ y = 0) (hw : #(univ.filter (y · ≠ 0)) < d) :
    y ∈ harmless (C := C) T S := by
  refine hd _ (funext fun c => ?_) ((hammingNorm_dataSum_le y).trans_lt hw)
  change (H *ᵥ dataSum T y) c = 0
  rw [← sum_spacetime_mulVec, hy]
  simp

/-! ### Degrees -/

omit [Fintype Q] [DecidableEq Q] in
theorem card_checks_spacetime {w : ℕ} (hw : ∀ q, #(FlipDecoder.nbr H q) ≤ w) (h2 : 2 ≤ w)
    (f : (Fin T × Q) ⊕ (Fin T × C)) : #(FlipDecoder.nbr (spacetime H T) f) ≤ w := by
  classical
  obtain ⟨t, q⟩ | ⟨t, c⟩ := f
  · refine le_trans ?_ (hw q)
    refine card_le_card_of_injOn Prod.snd (fun d hd => ?_) fun d hd d' hd' h => ?_
    · have := mem_checks.1 hd
      simp only [spacetime, Sum.elim_inl] at this
      split_ifs at this
      · exact mem_checks.2 this
      · exact absurd rfl this
    · have e1 := mem_checks.1 hd
      have e2 := mem_checks.1 hd'
      simp only [spacetime, Sum.elim_inl] at e1 e2
      split_ifs at e1 e2 with h3 h4
      · exact Prod.ext (Fin.ext (h3.trans h4.symm)) h
      · exact absurd rfl e2
      · exact absurd rfl e1
      · exact absurd rfl e1
  · refine le_trans ?_ h2
    refine (card_le_card (t := {(Fin.castSucc t, c), (Fin.succ t, c)}) fun d hd => ?_).trans
      card_le_two
    have := mem_checks.1 hd
    simp only [spacetime, Sum.elim_inr] at this
    split_ifs at this with h3
    · obtain ⟨h4, h5 | h5⟩ := h3
      · simp [Prod.ext_iff, Fin.ext_iff, h4, h5]
      · simp [Prod.ext_iff, Fin.ext_iff, h4, h5]
    · exact absurd rfl this

omit [DecidableEq Q] in
theorem card_row_spacetime {ρ : ℕ} (hρ : ∀ c, #(univ.filter fun q => H c q ≠ 0) ≤ ρ)
    (d : Fin (T + 1) × C) :
    #(univ.filter fun f => spacetime H T d f ≠ 0) ≤ ρ + 2 := by
  classical
  obtain ⟨t, c⟩ := d
  have hsub : (univ.filter fun f => spacetime H T (t, c) f ≠ 0) ⊆
      ((univ.filter fun q => H c q ≠ 0).biUnion fun q =>
          (univ.filter fun s : Fin T => s.val = t.val).image fun s => (Sum.inl (s, q) :
            (Fin T × Q) ⊕ (Fin T × C))) ∪
        (univ.filter fun s : Fin T => s.val = t.val ∨ s.val + 1 = t.val).image
          fun s => Sum.inr (s, c) := by
    intro f hf
    have := (mem_filter.1 hf).2
    obtain ⟨s, q⟩ | ⟨s, c'⟩ := f
    · simp only [spacetime, Sum.elim_inl] at this
      split_ifs at this with h
      swap
      · exact absurd rfl this
      refine mem_union_left _ (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, this⟩,
        mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ _, h.symm⟩, rfl⟩⟩)
    · simp only [spacetime, Sum.elim_inr] at this
      split_ifs at this with h
      · obtain ⟨rfl, h⟩ := h
        exact mem_union_right _ (mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ _, by omega⟩, rfl⟩)
      · exact absurd rfl this
  have hone : ∀ (P : Fin T → Prop) [DecidablePred P], (∀ a b, P a → P b → a = b) →
      #(univ.filter P) ≤ 1 := fun P _ h =>
    card_le_one.2 fun a ha b hb => h a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · calc _ ≤ ∑ q ∈ univ.filter (fun q => H c q ≠ 0),
          #((univ.filter fun s : Fin T => s.val = t.val).image fun s => (Sum.inl (s, q) :
            (Fin T × Q) ⊕ (Fin T × C))) := card_biUnion_le
      _ ≤ ∑ _q ∈ univ.filter (fun q => H c q ≠ 0), 1 := sum_le_sum fun q _ =>
          card_image_le.trans (hone _ fun a b ha hb => Fin.ext (ha.trans hb.symm))
      _ ≤ ρ := by rw [sum_const, smul_eq_mul, mul_one]; exact hρ c
  · refine card_image_le.trans ((card_le_card (t := (univ.filter fun s : Fin T => s.val = t.val) ∪
      univ.filter fun s : Fin T => s.val + 1 = t.val) fun s hs => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add (hone _ fun a b ha hb => Fin.ext
        (ha.trans hb.symm)) (hone _ fun a b ha hb => Fin.ext (by omega)))))
    rcases (mem_filter.1 hs).2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)

/-! ### The failure bound -/

/-- **Cluster decoding with noisy syndrome measurement.** Let the qubits of the code lie in at
most `w ≥ 2` checks, the checks have weight at most `ρ`, and every vector of the kernel of `H` of
weight less than `d` be harmless. For `T` rounds with local stochastic qubit and measurement errors
of rate `p ≤ q ^ (12 w + 1)` and `r = 2 e Δ q < 1`, `Δ = w (ρ + 2)`, the cluster decoder of the
space-time matrix fails with probability at most `T (|Q| + |C|) / (e Δ) · r ^ k / (1 - r)` for
every `k ≥ 1` with `(Δ + 1) ^ k < d`, whatever solutions it takes in the clusters. -/
theorem prob_spacetime_fail_le {S : Submodule F2 (Q → F2)} {d w ρ k : ℕ}
    (hd : ∀ x, H *ᵥ x = 0 → hammingNorm x < d → x ∈ S)
    (hw : ∀ q, #(FlipDecoder.nbr H q) ≤ w) (hw2 : 2 ≤ w)
    (hρ : ∀ c, #(univ.filter fun q => H c q ≠ 0) ≤ ρ)
    {W : Finset ((Fin T × Q) ⊕ (Fin T × C)) → ℝ} {p q : ℝ}
    (h : IsLocalStochastic W (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ (12 * w + 1)) (hr : 2 * Real.exp 1 * ((w * (ρ + 2) : ℕ) : ℝ) * q < 1)
    (hk : 1 ≤ k) (hkd : (w * (ρ + 2) + 1) ^ k < d) :
    eventProb W (Fails (spacetime H T) (harmless (C := C) T S)) ≤
      (T * (Fintype.card Q + Fintype.card C) : ℝ) / (Real.exp 1 * ((w * (ρ + 2) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((w * (ρ + 2) : ℕ) : ℝ) * q) ^ k /
          (1 - 2 * Real.exp 1 * ((w * (ρ + 2) : ℕ) : ℝ) * q) := by
  classical
  have hΔ := card_neighbor_le (H := spacetime H T) (card_checks_spacetime hw hw2)
    (card_row_spacetime hρ)
  have h1 : 1 ≤ w * (ρ + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have := prob_fail_le (H := spacetime H T) (S := harmless T S) (d := d)
    (fun y hy hw' => spacetime_distance hd y hy hw') (card_checks_spacetime hw hw2) hΔ h1 h hp0
    hq0 hq1 hpq hr hk hkd
  convert this using 4
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

/-! ### Hypergraph products of Gallager codes -/

set_option synthInstance.maxSize 1024 in
/-- **A positive-rate quantum LDPC family decoded by clusters with noisy measurement.** For every
`D`, `r = 8`, `c = 4` and `16 D⁷ 8⁴ ≤ 8 b` there is a hypergraph product of a Gallager code with
`n = 8 b`: `N = n² + m²` qubits with `m ≤ 4 b`, at least `(n - 4 b)² ≥ N / 5` logical qubits,
checks of weight at most `12`, qubits in at most `12` checks, and `X`-distance greater than `D`.
Its `X`-errors decoded by clusters over `T` rounds with noisy measurement fail with probability at
most `T (N + M) / (e Δ) · r ^ k / (1 - r)` for every `k ≥ 1` with `(Δ + 1) ^ k ≤ D`, where
`Δ = 168`, `M` is the number of `Z`-checks, `r = 2 e Δ q < 1` and the rate is `p ≤ q ^ 145`. -/
theorem exists_hgp_spacetime {b D : ℕ} (hD : 16 * D ^ 7 * 8 ^ 4 ≤ b * 8) :
    ∃ (m : ℕ) (H : Matrix (Fin m) (Fin b × Fin 8) F2), m ≤ 4 * b ∧
      (b * 8 - 4 * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (D + 1) ∧ (CSSCode.hgp H H).ZDistGE (D + 1) ∧
      ∀ (T k : ℕ)
        {W : Finset ((Fin T × ((Fin b × Fin 8) × (Fin b × Fin 8) ⊕ Fin m × Fin m)) ⊕
          (Fin T × ((Fin b × Fin 8) × Fin m))) → ℝ} {p q : ℝ},
        IsLocalStochastic W (fun _ => p) → 0 ≤ p → 0 ≤ q → q ≤ 1 → p ≤ q ^ 145 →
        2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q < 1 → 1 ≤ k → 169 ^ k ≤ D →
        eventProb W (Fails (spacetime (hgpHZ H H) T) (harmless T (CSSCode.hgp H H).C_X)) ≤
          (T * (Fintype.card ((Fin b × Fin 8) × (Fin b × Fin 8) ⊕ Fin m × Fin m) +
              Fintype.card ((Fin b × Fin 8) × Fin m)) : ℝ) / (Real.exp 1 * ((168 : ℕ) : ℝ)) *
            (2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q) ^ k /
              (1 - 2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q) := by
  obtain ⟨m, H, hm, hZrow, hZcol, -, -, hk, hX, hZ⟩ :=
    HGPGallager.exists_hgp_gallager (b := b) (r := 8) (c := 4) (D := D) (by norm_num) le_rfl hD
  refine ⟨m, H, hm, hk, hX, hZ, fun T k W p q h hp0 hq0 hq1 hpq hr hk1 hkD => ?_⟩
  have hd : ∀ x, hgpHZ H H *ᵥ x = 0 → hammingNorm x < D + 1 → x ∈ (CSSCode.hgp H H).C_X := by
    intro x hx hw
    exact hX x (by
      change x ∈ (LinearCode.ofGenerator (hgpHZ H H)).dual
      rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      exact hx) hw
  exact prob_spacetime_fail_le (w := 12) (ρ := 12) hd (fun v => hZcol v) (by norm_num)
    (fun c => hZrow c.1 c.2) h hp0 hq0 hq1 hpq hr hk1 (by
      have h169 : 12 * (12 + 2) + 1 = 169 := by norm_num
      rw [h169]
      omega)

end ClusterGrowth
