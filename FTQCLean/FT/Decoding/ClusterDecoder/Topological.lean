/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ClusterDecoder.Threshold
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Cluster decoders with an exponent linear in the distance

For general codes the failure exponent of a cluster decoder is only of order `log d`
(`FTQCLean/FT/Decoding/ClusterDecoder/QuantumLimit.lean`). The exponent is the *diameter* of the
smallest connected logical errors, in the graph of faults that share a check. We say that `H` has
*trivial narrow cycles* up to `k` for a space `S` of harmless errors if every connected vector of
the kernel in which all distances are at most `k` lies in `S` (`NarrowTrivial`). In topological
codes this holds with `k` linear in the distance.

## Main results

* `prob_fail_le_of_narrow`: if narrow cycles are trivial up to `k ≥ 1`, a cluster decoder fails with
  probability at most `|F| / (e Δ) · r ^ k / (1 - r)`, with any solutions in the clusters.
* `narrowTrivial_surface`: for the surface code of distance `m + 1` with open boundaries, narrow
  cycles are trivial up to every `k < m`.
* `prob_surface_fail_le`: so union-find decoding of the surface code with perfect syndrome
  measurement fails with probability at most `n · r ^ (d - 2)` up to a constant below a constant
  rate, for the decoder that is defined for all parity-check matrices. For a graph such as this one,
  `UnionFind.prob_uf_fail_le` is the more precise statement.
-/

open Finset Matrix

namespace ClusterGrowth

section General

variable {C F : Type*} [Fintype C] [Fintype F]

/-- Every connected vector of the kernel in which all distances are at most `k` lies in `S`. -/
def NarrowTrivial (H : Matrix C F F2) (S : Submodule F2 (F → F2)) (k : ℕ) : Prop :=
  ∀ y : F → F2, H *ᵥ y = 0 → (faultGraph H).IsConnectedFinset (univ.filter fun f => y f ≠ 0) →
    (∀ a b, y a ≠ 0 → y b ≠ 0 → (faultGraph H).dist a b ≤ k) → y ∈ S

variable {H : Matrix C F F2}

/-- A vector of the kernel outside `S` has a connected part that is in the kernel and outside
`S`. -/
theorem exists_connected_part {S : Submodule F2 (F → F2)} {y : F → F2} (hy : H *ᵥ y = 0)
    (hyS : y ∉ S) : ∃ y' : F → F2, H *ᵥ y' = 0 ∧ y' ∉ S ∧
      (faultGraph H).IsConnectedFinset (univ.filter fun f => y' f ≠ 0) ∧
      ∀ f, y' f ≠ 0 → y f ≠ 0 := by
  classical
  have hsum : ∀ T : Finset F, ∑ f ∈ T, S.mkQ (Pi.single f (y f)) = S.mkQ (T.piecewise y 0) := by
    intro T
    rw [← map_sum]
    congr 1
    funext f
    rw [Finset.sum_apply]
    by_cases hf : f ∈ T
    · rw [sum_eq_single_of_mem f hf fun b _ hb => by simp [Ne.symm hb]]
      simp [hf]
    · rw [sum_eq_zero fun b hb => ?_]
      · simp [hf]
      · have : f ≠ b := fun h => hf (h ▸ hb)
        simp [this]
  have hall : ((univ.filter (y · ≠ 0)).piecewise y 0 : F → F2) = y := by
    funext f
    by_cases hf : y f = 0 <;> simp [hf]
  obtain ⟨Y, hYy, hconn, hiso, hne⟩ :=
    (faultGraph H).exists_isolated_connected_sum_ne_zero (univ.filter (y · ≠ 0))
      (fun f => S.mkQ (Pi.single f (y f))) (by
        rw [hsum, hall]
        exact fun h => hyS ((Submodule.Quotient.mk_eq_zero S).1 h))
  rw [hsum] at hne
  have hsupp : (univ.filter fun f => (Y.piecewise y 0 : F → F2) f ≠ 0) = Y := by
    ext f
    by_cases hf : f ∈ Y
    · simpa [hf] using (mem_filter.1 (hYy hf)).2
    · simp [hf]
  refine ⟨Y.piecewise y 0, funext fun c => ?_,
    fun h => hne ((Submodule.Quotient.mk_eq_zero S).2 h), hsupp.symm ▸ hconn, fun f hf => ?_⟩
  · rw [Pi.zero_apply]
    by_cases hc : ∃ f ∈ Y, c ∈ FlipDecoder.nbr H f
    · obtain ⟨f, hf, hcf⟩ := hc
      rw [mulVec_congr (y := y), hy, Pi.zero_apply]
      intro g hg
      by_cases hgY : g ∈ Y
      · simp [hgY]
      · have : y g = 0 := by
          by_contra hyg
          exact hiso f hf g (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hyg⟩, hgY⟩)
            ⟨fun h => hgY (h ▸ hf), c, hcf, hg⟩
        simp [hgY, this]
    · push Not at hc
      rw [mulVec_congr (y := 0), mulVec_zero, Pi.zero_apply]
      intro g hg
      have : g ∉ Y := fun h => hc g h hg
      simp [this]
  · by_cases hfY : f ∈ Y
    · simpa [hfY] using hf
    · simp [hfY] at hf

variable [DecidableEq C] [DecidableEq F] [DecidableRel (faultGraph H).Adj] {w Δ : ℕ}
  {W : Finset F → ℝ} {p q : ℝ}

/-- **Cluster decoders under a condition on the diameter of logical errors.** If connected vectors
of the kernel of diameter at most `k ≥ 1` are harmless, the decoder fails with probability at most
`|F| / (e Δ) · r ^ k / (1 - r)`. -/
theorem prob_fail_le_of_narrow {S : Submodule F2 (F → F2)} {k : ℕ} (hS : NarrowTrivial H S k)
    (hw : ∀ f, #(FlipDecoder.nbr H f) ≤ w)
    (hΔ : ∀ f, #((faultGraph H).neighborFinset f) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (h : IsLocalStochastic W (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ (12 * w + 1)) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) (hk : 1 ≤ k) :
    eventProb W (Fails H S) ≤
      (Fintype.card F : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ k /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine (eventProb_mono h.nonneg fun Φ hΦ => ?_).trans
    (prob_wide_le hw hΔ hΔ1 h hp0 hq0 hq1 hpq hr hk)
  obtain ⟨z, x, hz, hx, hfail⟩ := hΦ
  have hker : H *ᵥ (z + x) = 0 := by rw [mulVec_add, hx.2, F2.vec_add_self]
  obtain ⟨y, hy, hyS, hconn, hsub⟩ := exists_connected_part hker hfail
  by_contra hno
  refine hyS (hS y hy hconn fun a b ha hb => ?_)
  by_contra hab
  refine hno ⟨z, x, hz, hx, univ.filter fun f => y f ≠ 0, ?_, fun f hf =>
    hsub f (mem_filter.1 hf).2, a, mem_filter.2 ⟨mem_univ _, ha⟩, b,
    mem_filter.2 ⟨mem_univ _, hb⟩, not_le.1 hab⟩
  convert hconn

omit [DecidableEq C] [DecidableEq F] in
/-- With checks of weight at most `ρ` and at most `w` checks per fault, a fault shares a check with
at most `w ρ` others. -/
theorem card_neighbor_le {ρ : ℕ} (hw : ∀ f, #(FlipDecoder.nbr H f) ≤ w)
    (hρ : ∀ c, #(univ.filter fun f => H c f ≠ 0) ≤ ρ) (f : F) :
    #((faultGraph H).neighborFinset f) ≤ w * ρ := by
  classical
  have h : (faultGraph H).neighborFinset f ⊆
      (FlipDecoder.nbr H f).biUnion fun c => univ.filter fun g => H c g ≠ 0 := by
    intro g hg
    obtain ⟨-, c, h1, h2⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hg
    exact mem_biUnion.2 ⟨c, h1, mem_filter.2 ⟨mem_univ _, mem_checks.1 h2⟩⟩
  calc _ ≤ ∑ c ∈ FlipDecoder.nbr H f, #(univ.filter fun g => H c g ≠ 0) :=
        (card_le_card h).trans card_biUnion_le
    _ ≤ ∑ _c ∈ FlipDecoder.nbr H f, ρ := sum_le_sum fun c _ => hρ c
    _ = #(FlipDecoder.nbr H f) * ρ := by rw [sum_const, smul_eq_mul]
    _ ≤ w * ρ := Nat.mul_le_mul_right _ (hw f)

end General

/-! ### The surface code -/

section Surface

variable {m : ℕ}

/-- A vector of even weight is a sum of rows of the check matrix of the repetition code. -/
theorem exists_vecMul_openRep {v : Fin (m + 1) → F2} (hv : ∑ i, v i = 0) :
    ∃ u : Fin m → F2, u ᵥ* openRepCheck m = v := by
  have h : v ∈ LinearCode.ofGenerator (openRepCheck m) := by
    rw [← LinearCode.dual_dual (LinearCode.ofGenerator (openRepCheck m)),
      LinearCode.dual_ofGenerator, ofCheck_openRepCheck_eq_span, LinearCode.mem_dual]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [dotProduct, ← mul_sum, hv]
  exact LinearCode.mem_ofGenerator.1 h

/-- The `X`-checks of the surface code. -/
abbrev surfaceHX (m : ℕ) := hgpHX (openRepCheck m) (openRepCheck m)

/-- A vector of the kernel whose sums over the second factor vanish is a stabilizer. -/
theorem mem_of_proj_eq_zero {y : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m) → F2}
    (hy : surfaceHX m *ᵥ y = 0) (hproj : ∀ f, ∑ g, y (.inl (f, g)) = 0) :
    y ∈ (surfaceCode m).C_Z := by
  choose u hu using fun f => exists_vecMul_openRep (hproj f)
  -- subtract the stabilizer with coefficients `u`
  set s : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m) → F2 :=
    (fun a : Fin (m + 1) × Fin m => u a.1 a.2) ᵥ* hgpHZ (openRepCheck m) (openRepCheck m) with hs
  have hsS : s ∈ (surfaceCode m).C_Z := LinearCode.mem_ofGenerator.2 ⟨_, rfl⟩
  have hsk : surfaceHX m *ᵥ s = 0 := by
    rw [hs, ← mulVec_transpose, mulVec_mulVec, hgpHX_mul_hgpHZ_transpose, zero_mulVec]
  have hsl : ∀ f g, s (.inl (f, g)) = y (.inl (f, g)) := by
    intro f g
    rw [← congrFun (hu f) g, hs]
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, hgpHZ_apply_inl, mul_ite, mul_zero]
    rw [sum_eq_single_of_mem f (mem_univ _) fun f' _ hne => by simp [hne]]
    simp
  have hdiff : y + s = 0 := by
    funext q
    obtain ⟨f, g⟩ | ⟨c₁, c₂⟩ := q
    · rw [Pi.add_apply, hsl, Pi.zero_apply, F2.add_self]
    · have hk : surfaceHX m *ᵥ (y + s) = 0 := by rw [mulVec_add, hy, hsk, add_zero]
      have h1 : (openRepCheck m)ᵀ *ᵥ (fun c₂ => (y + s) (.inr (c₁, c₂))) = 0 := by
        funext g
        have h2 := congrFun hk (c₁, g)
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
          hgpHX_apply_inr, Pi.add_apply, hsl, F2.add_self, mul_zero,
          sum_const_zero, zero_add, Pi.zero_apply, ite_mul, zero_mul] at h2
        rw [sum_eq_single_of_mem c₁ (mem_univ _) fun c _ hne => by simp [hne.symm]] at h2
        simpa [mulVec, dotProduct] using h2
      have h3 : (fun c₂ => (y + s) (.inr (c₁, c₂))) ∈ LinearCode.ofCheck (openRepCheck m)ᵀ :=
        LinearCode.mem_ofCheck.2 h1
      rw [ofCheck_openRepCheck_transpose_eq_bot, Submodule.mem_bot] at h3
      exact congrFun h3 c₂
  have : y = s := by
    rw [← add_zero y, ← F2.vec_add_self s, ← add_assoc, hdiff, zero_add]
  rw [this]
  exact hsS

/-- The first coordinate of a qubit, in half steps. -/
def coord : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m) → ℕ
  | .inl (f, _) => 2 * f.val
  | .inr (c, _) => 2 * c.val + 1

theorem coord_le {q q' : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)}
    (h : (faultGraph (surfaceHX m)).Adj q q') : coord q' ≤ coord q + 2 := by
  obtain ⟨-, ⟨c, g⟩, h1, h2⟩ := h
  have key : ∀ q, (c, g) ∈ FlipDecoder.nbr (surfaceHX m) q → 2 * c.val ≤ coord q ∧
      coord q ≤ 2 * c.val + 2 := by
    rintro (⟨f, g'⟩ | ⟨c₁, c₂⟩) hq
    · rw [mem_checks, surfaceHX, hgpHX_apply_inl] at hq
      have h3 : openRepCheck m c f ≠ 0 := fun h => hq (by simp [h])
      have h4 : f.val = c.val ∨ f.val = c.val + 1 := by
        by_contra h
        exact h3 (by simp only [openRepCheck, of_apply, h, ite_false])
      simp only [coord]
      omega
    · rw [mem_checks, surfaceHX, hgpHX_apply_inr] at hq
      have h3 : c = c₁ := by
        by_contra h
        exact hq (ite_eq_right h)
      simp only [coord, h3]
      omega
  have h3 := key q h1
  have h4 := key q' h2
  omega

/-- **Logical errors of the surface code are wide**: connected vectors of the kernel in which all
distances are less than `m`, for the code of distance `m + 1`, are stabilizers. -/
theorem narrowTrivial_surface {k : ℕ} (hk : k < m) :
    NarrowTrivial (surfaceHX m) (surfaceCode m).C_Z k := by
  intro y hy hconn hdist
  refine mem_of_proj_eq_zero hy ?_
  -- the sums over the second factor form a codeword of the repetition code
  have hmem : (fun f => ∑ g, y (.inl (f, g))) ∈ LinearCode.ofCheck (openRepCheck m) := by
    rw [LinearCode.mem_ofCheck]
    funext c
    have h1 : ∑ g, (surfaceHX m *ᵥ y) (c, g) = 0 := by simp [hy]
    have h2 : ∀ c₂, ∑ g, openRepCheck m c₂ g = 0 := fun c₂ => by
      have h3 := openRepCheck_mulVec_apply m (fun _ => 1) c₂
      simp only [mulVec, dotProduct, mul_one] at h3
      exact h3.trans (F2.add_self 1)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHX_apply_inl,
      hgpHX_apply_inr, sum_add_distrib, ite_mul, zero_mul] at h1
    have h4 : ∑ g, ∑ c₁, ∑ c₂, (if c = c₁ then openRepCheck m c₂ g * y (.inr (c₁, c₂)) else 0) =
        0 := by
      rw [sum_comm]
      refine sum_eq_zero fun c₁ _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun c₂ _ => ?_
      by_cases h : c = c₁
      · simp only [h, ite_true]
        rw [← sum_mul, h2, zero_mul]
      · simp [h]
    rw [h4, add_zero, sum_comm] at h1
    simp only [sum_ite_eq, mem_univ, ite_true] at h1
    simpa only [mulVec, dotProduct, mul_sum, Pi.zero_apply] using h1
  rw [ofCheck_openRepCheck_eq_span] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have hconst : ∀ f, ∑ g, y (.inl (f, g)) = a := fun f => by
    rw [← congrFun ha f]; simp
  intro f
  rw [hconst]
  by_contra hne
  have hex : ∀ f, ∃ g, y (.inl (f, g)) ≠ 0 := fun f => by
    obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero ((hconst f).trans_ne hne)
    exact ⟨g, hg⟩
  obtain ⟨g, hg⟩ := hex 0
  obtain ⟨g', hg'⟩ := hex (Fin.last m)
  have h1 := hdist _ _ hg hg'
  -- a walk moves the coordinate by at most two in a step
  have hwalk : ∀ {q q'} (p : (faultGraph (surfaceHX m)).Walk q q'),
      coord q' ≤ coord q + 2 * p.length := by
    intro q q' p
    induction p with
    | nil => simp
    | cons hadj p ih =>
      have := coord_le hadj
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨p, -⟩ := dist_lt_card hconn (mem_filter.2 ⟨mem_univ _, hg⟩)
    (mem_filter.2 ⟨mem_univ _, hg'⟩)
  obtain ⟨p', hp'⟩ := p.reachable.exists_walk_length_eq_dist
  have h2 := hwalk p'
  simp only [coord, Fin.val_zero, Fin.val_last] at h2
  omega

theorem card_checks_surface (f : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)) :
    #(FlipDecoder.nbr (surfaceHX m) f) ≤ 2 := colWeightLe_hgpHX_openRepCheck m f

/-- **Union-find decoding of the surface code with a linear exponent**, as an instance of the
theorem for general cluster decoders: for the code of distance `d = m + 1 ≥ 3` and `Z`-errors of
rate at most `q ^ 25` with `r = 16 e q < 1`, the decoder fails with probability at most
`n / (8 e) · r ^ (d - 2) / (1 - r)`, whatever solutions it takes in the clusters. -/
theorem prob_surface_fail_le (hm : 2 ≤ m)
    {W : Finset ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)) → ℝ} {p q : ℝ}
    (h : IsLocalStochastic W (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ 25) (hr : 16 * Real.exp 1 * q < 1) :
    eventProb W (Fails (surfaceHX m) (surfaceCode m).C_Z) ≤
      ((m + 1 : ℝ) ^ 2 + m ^ 2) / (8 * Real.exp 1) * (16 * Real.exp 1 * q) ^ (m - 1) /
        (1 - 16 * Real.exp 1 * q) := by
  classical
  have hΔ : ∀ f, #((faultGraph (surfaceHX m)).neighborFinset f) ≤ 8 :=
    card_neighbor_le (w := 2) (ρ := 4) card_checks_surface fun c =>
      rowWeightLe_hgpHX_openRepCheck m c
  have h2 : 2 * Real.exp 1 * ((8 : ℕ) : ℝ) * q = 16 * Real.exp 1 * q := by push_cast; ring
  have h1 := prob_fail_le_of_narrow (narrowTrivial_surface (k := m - 1) (by omega))
    card_checks_surface hΔ (by norm_num) h hp0 hq0 hq1 hpq (h2 ▸ hr) (by omega)
  rw [card_qubits_surfaceCode, h2] at h1
  push_cast at h1
  rwa [mul_comm (Real.exp 1)] at h1

end Surface

end ClusterGrowth
