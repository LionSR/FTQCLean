/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumMDSLength
import FTQCLean.Stabilizer.FieldSingleton

/-!
# Quantum MDS codes are pure

Let `V ⊆ 𝔽_q^{2n}` be an isotropic subspace of dimension `2(d - 1)` with `n ≥ 2d - 1` (so at
least one logical register), such that every vector of `V^⊥` of weight below `d` lies in `V`.
Then every nonzero vector of `V` has weight at least `n - d + 2` (`Symp.weight_ge_of_mds`). In
particular the code is pure (`Symp.pure_of_mds`): no nonzero vector of `V^⊥` has weight below
`d`. This is Rains' theorem that quantum MDS codes are pure, and it removes the purity
hypothesis from the quantum MDS length bound (`FieldStabCode.card_le_of_isMDS`).

**Proof.** Write `E_T` for the vectors supported on `T`, a space of dimension `2|T|`, and
`N = V^⊥`. For every subspace `P` and every `A`, duality gives
`dim (P ∩ E_{Aᶜ}) + 2|A| = dim P + dim (P^⊥ ∩ E_A)` (`Symp.finrank_inf_vanishOn`). Take
`|T| = d - 1`. A vector of `N ∩ E_T` has weight below `d`, so it lies in `V`, and
`V ∩ E_T = N ∩ E_T`. The formula with `P = N`, `A = Tᶜ` gives
`dim (N ∩ E_T) = dim (V ∩ E_{Tᶜ})`, since `dim N = 2|Tᶜ|`. Hence
`|V ∩ E_T| = |V ∩ E_{Tᶜ}|` for every `(d - 1)`-set `T`.

Summing over all `(d - 1)`-sets and counting each `s ∈ V` by its support `W`:
`∑_s #{T ⊇ W} = ∑_s #{T disjoint from W}`, that is
`∑_s C(n - |W|, d - 1 - |W|) = ∑_s C(n - |W|, d - 1)`. Since `2(d - 1) < n`, each term on the left
is at most the one on the right, strictly when `0 < |W| ≤ n - d + 1`. So no nonzero `s ∈ V` has
weight at most `n - d + 1`.

## References

* E. M. Rains, *Nonbinary quantum codes*, IEEE Trans. Inf. Theory 45 (1999), Theorem 6.
* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over finite
  fields*, IEEE Trans. Inf. Theory 52 (2006), Corollary 60.
-/

open Finset Module

namespace QuantumMDSPure

/-- `C(m, j) < C(m, j + 1)` below the middle. -/
theorem choose_lt_choose_succ {m j : ℕ} (h : 2 * j + 1 < m) :
    m.choose j < m.choose (j + 1) := by
  have h1 := Nat.choose_succ_right_eq m j
  have h2 : 0 < m.choose j := Nat.choose_pos (by omega)
  have h3 : m.choose j * (j + 1) < m.choose (j + 1) * (j + 1) := by
    rw [h1]
    exact (Nat.mul_lt_mul_left h2).2 (by omega)
  exact Nat.lt_of_mul_lt_mul_right h3

theorem choose_lt_of_le_half {m a c : ℕ} (hac : a < c) (hc : 2 * c ≤ m) :
    m.choose a < m.choose c := by
  obtain ⟨e, rfl⟩ : ∃ e, c = a + 1 + e := ⟨c - (a + 1), by omega⟩
  induction e with
  | zero => exact choose_lt_choose_succ (by omega)
  | succ e ih =>
    exact (ih (by omega) (by omega)).trans (choose_lt_choose_succ (by omega))

/-- `C(m, a) < C(m, b)` when `a < b` and `a + b < m`. -/
theorem choose_lt_choose {m a b : ℕ} (hab : a < b) (h : a + b < m) :
    m.choose a < m.choose b := by
  rcases le_or_gt (2 * b) m with hb | hb
  · exact choose_lt_of_le_half hab hb
  · rw [← Nat.choose_symm (show b ≤ m by omega)]
    exact choose_lt_of_le_half (by omega) (by omega)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_filter_disjoint (W : Finset ι) (k : ℕ) :
    #((powersetCard k (univ : Finset ι)).filter fun T => Disjoint W T) =
      (Fintype.card ι - #W).choose k := by
  have : (powersetCard k (univ : Finset ι)).filter (fun T => Disjoint W T) =
      powersetCard k Wᶜ := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [← le_compl_iff_disjoint_left]
    exact and_comm
  rw [this, card_powersetCard, card_compl]

theorem card_filter_superset {W : Finset ι} {k : ℕ} (hW : #W ≤ k) :
    #((powersetCard k (univ : Finset ι)).filter fun T => W ⊆ T) =
      (Fintype.card ι - #W).choose (k - #W) := by
  rw [← card_compl, ← card_powersetCard]
  refine card_nbij' (fun T => T \ W) (fun U => U ∪ W) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_coe, mem_filter, mem_powersetCard] at hT
    rw [mem_coe, mem_powersetCard]
    refine ⟨fun i hi => mem_compl.2 (mem_sdiff.1 hi).2, ?_⟩
    rw [card_sdiff_of_subset hT.2, hT.1.2]
  · intro U hU
    rw [mem_coe, mem_powersetCard] at hU
    have hdisj : Disjoint U W := by
      rw [← le_compl_iff_disjoint_right]
      exact hU.1
    rw [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hdisj, hU.2]
    omega
  · intro T hT
    rw [mem_coe, mem_filter, mem_powersetCard] at hT
    exact sdiff_union_of_subset hT.2
  · intro U hU
    rw [mem_coe, mem_powersetCard] at hU
    have hdisj : Disjoint U W := by
      rw [← le_compl_iff_disjoint_right]
      exact hU.1
    exact union_sdiff_cancel_right hdisj

theorem card_filter_superset_eq_zero {W : Finset ι} {k : ℕ} (hW : k < #W) :
    #((powersetCard k (univ : Finset ι)).filter fun T => W ⊆ T) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro T hT hWT
  have := card_le_card hWT
  rw [(mem_powersetCard.1 hT).2] at this
  omega

/-- Fewer `k`-sets contain a nonempty `W` than avoid it, when `2k < n` and `|W| + k ≤ n`. -/
theorem card_filter_superset_lt {W : Finset ι} {k : ℕ} (hk : 2 * k < Fintype.card ι)
    (hW : W.Nonempty) (hWk : #W + k ≤ Fintype.card ι) :
    #((powersetCard k (univ : Finset ι)).filter fun T => W ⊆ T) <
      #((powersetCard k (univ : Finset ι)).filter fun T => Disjoint W T) := by
  have hW0 := hW.card_pos
  rw [card_filter_disjoint]
  rcases le_or_gt #W k with h | h
  · rw [card_filter_superset h]
    exact choose_lt_choose (by omega) (by omega)
  · rw [card_filter_superset_eq_zero h]
    exact Nat.choose_pos (by omega)

theorem card_filter_superset_le (W : Finset ι) {k : ℕ} (hk : 2 * k < Fintype.card ι) :
    #((powersetCard k (univ : Finset ι)).filter fun T => W ⊆ T) ≤
      #((powersetCard k (univ : Finset ι)).filter fun T => Disjoint W T) := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp
  rcases le_or_gt #W k with h | h
  · exact (card_filter_superset_lt hk hW (by omega)).le
  · rw [card_filter_superset_eq_zero h]
    exact Nat.zero_le _

end QuantumMDSPure

namespace Symp

open QuantumMDSPure

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The dual of a sum is the intersection of the duals. -/
theorem dual_sup (P Q : Submodule K (Symp ι K)) : dual (P ⊔ Q) = dual P ⊓ dual Q := by
  ext w
  simp only [Submodule.mem_inf, mem_dual]
  constructor
  · intro h
    exact ⟨fun v hv => h v (Submodule.mem_sup_left hv),
      fun v hv => h v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, LinearMap.add_apply, h1 a ha, h2 b hb, add_zero]

/-- The dual of an intersection is the sum of the duals. -/
theorem dual_inf (P Q : Submodule K (Symp ι K)) : dual (P ⊓ Q) = dual P ⊔ dual Q := by
  rw [← dual_dual (dual P ⊔ dual Q), dual_sup]
  simp only [dual_dual]

/-- A vector vanishing on `B` is orthogonal to one vanishing on `Bᶜ`. -/
theorem form_eq_zero_of_vanishOn [DecidableEq ι] {B : Finset ι} {v y : Symp ι K}
    (hv : v ∈ vanishOn B) (hy : y ∈ vanishOn Bᶜ) : form v y = 0 := by
  rw [form_apply]
  have hterm : ∀ i, v (Sum.inr i) * y (Sum.inl i) = 0 ∧ v (Sum.inl i) * y (Sum.inr i) = 0 := by
    intro i
    by_cases hiB : i ∈ B
    · obtain ⟨h1, h2⟩ := (mem_vanishOn.1 hv) i hiB
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := (mem_vanishOn.1 hy) i (mem_compl.2 hiB)
      simp [h1, h2]
  simp only [dotProduct, Symp.z, Symp.x, LinearMap.funLeft_apply]
  rw [Finset.sum_eq_zero fun i _ => (hterm i).1, Finset.sum_eq_zero fun i _ => (hterm i).2,
    sub_zero]

/-- The dual of the vectors vanishing on `B` is the vectors vanishing on `Bᶜ`. -/
theorem dual_vanishOn [DecidableEq ι] (B : Finset ι) :
    dual (vanishOn (K := K) B) = vanishOn Bᶜ := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    exact mem_dual.2 fun v hv => form_eq_zero_of_vanishOn hv hy
  · have h1 := finrank_add_finrank_dual (vanishOn (K := K) B)
    have h2 := finrank_vanishOn (K := K) B
    have h3 := finrank_vanishOn (K := K) Bᶜ
    have h4 := card_compl B
    have h5 := card_le_univ B
    omega

/-- **Restriction and duality.** For a subspace `P` and a set `A`,
`dim (P ∩ E_{Aᶜ}) + 2|A| = dim P + dim (P^⊥ ∩ E_A)`, where `E_T` is the space of vectors
supported on `T`. -/
theorem finrank_inf_vanishOn [DecidableEq ι] (P : Submodule K (Symp ι K)) (A : Finset ι) :
    finrank K ↥(P ⊓ vanishOn A) + 2 * #A =
      finrank K P + finrank K ↥(dual P ⊓ vanishOn Aᶜ) := by
  have h1 := finrank_add_finrank_dual (P ⊓ vanishOn A)
  rw [dual_inf, dual_vanishOn] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (dual P) (vanishOn (K := K) Aᶜ)
  have h3 := finrank_add_finrank_dual P
  have h4 := finrank_vanishOn (K := K) Aᶜ
  have h5 := card_compl A
  have h6 := card_le_univ A
  omega

variable [DecidableEq K]

theorem mem_vanishOn_iff_disjoint {B : Finset ι} {v : Symp ι K} :
    v ∈ vanishOn B ↔ Disjoint (support v) B := by
  rw [mem_vanishOn, disjoint_right]
  simp only [notMem_support]

variable [Finite K]

/-- **Quantum MDS codes have MDS stabilizers.** Let `V` be isotropic of dimension `2(d - 1)`
with `2d ≤ n + 1`, such that every vector of `V^⊥` of weight below `d` lies in `V`. Then every
nonzero vector of `V` has weight at least `n - d + 2`. -/
theorem weight_ge_of_mds (V : Submodule K (Symp ι K)) (hiso : V ≤ dual V) {d : ℕ}
    (hdim : finrank K V = 2 * (d - 1)) (hn : 2 * d ≤ Fintype.card ι + 1)
    (hdist : ∀ x ∈ dual V, weight x < d → x ∈ V) {v : Symp ι K} (hv : v ∈ V)
    (hv0 : v ≠ 0) : Fintype.card ι + 2 ≤ weight v + d := by
  classical
  cases nonempty_fintype K
  set n := Fintype.card ι with hn_def
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.zero_sub, mul_zero, Submodule.finrank_eq_zero] at hdim
    subst hdim
    exact absurd ((Submodule.mem_bot K).1 hv) hv0
  set k := d - 1 with hk
  have hkn : 2 * k < n := by omega
  set 𝒯 := powersetCard k (univ : Finset ι) with h𝒯
  -- `V ∩ E_T` and `V ∩ E_{Tᶜ}` have the same dimension
  have hrank : ∀ T ∈ 𝒯, finrank K ↥(V ⊓ vanishOn Tᶜ) = finrank K ↥(V ⊓ vanishOn T) := by
    intro T hT
    have hTk : #T = k := (mem_powersetCard.1 hT).2
    have heq : V ⊓ vanishOn Tᶜ = dual V ⊓ vanishOn Tᶜ := by
      refine le_antisymm (inf_le_inf_right _ hiso) fun x hx => ?_
      obtain ⟨hxN, hxT⟩ := Submodule.mem_inf.1 hx
      refine Submodule.mem_inf.2 ⟨hdist x hxN ?_, hxT⟩
      have hsub : support x ⊆ T := disjoint_compl_right_iff.1 (mem_vanishOn_iff_disjoint.1 hxT)
      have := card_le_card hsub
      simp only [weight]
      omega
    have h1 := finrank_inf_vanishOn (dual V) Tᶜ
    rw [dual_dual, compl_compl] at h1
    have h2 := finrank_add_finrank_dual V
    have h3 := card_compl T
    have h4 := card_le_univ T
    rw [heq]
    omega
  -- hence the same number of elements
  have key : ∀ P : Submodule K (Symp ι K), #(univ.filter (· ∈ P)) = Nat.card K ^ finrank K P := by
    intro P
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank
  have hsum : ∑ T ∈ 𝒯, #(univ.filter (· ∈ V ⊓ vanishOn Tᶜ)) =
      ∑ T ∈ 𝒯, #(univ.filter (· ∈ V ⊓ vanishOn T)) :=
    sum_congr rfl fun T hT => by rw [key, key, hrank T hT]
  -- double counting
  have hswap : ∀ (p : Finset ι → Symp ι K → Prop) [∀ T s, Decidable (p T s)],
      ∑ T ∈ 𝒯, #(univ.filter (p T)) = ∑ s, #(𝒯.filter fun T => p T s) := by
    intro p _
    simp only [card_filter]
    exact sum_comm
  rw [hswap (fun T s => s ∈ V ⊓ vanishOn Tᶜ), hswap (fun T s => s ∈ V ⊓ vanishOn T)] at hsum
  have e1 : ∀ s, (𝒯.filter fun T => s ∈ V ⊓ vanishOn Tᶜ) =
      𝒯.filter fun T => s ∈ V ∧ support s ⊆ T := fun s => by
    refine filter_congr fun T _ => ?_
    rw [Submodule.mem_inf, mem_vanishOn_iff_disjoint, disjoint_compl_right_iff]
  have e2 : ∀ s, (𝒯.filter fun T => s ∈ V ⊓ vanishOn T) =
      𝒯.filter fun T => s ∈ V ∧ Disjoint (support s) T := fun s => by
    refine filter_congr fun T _ => ?_
    rw [Submodule.mem_inf, mem_vanishOn_iff_disjoint]
  simp only [e1, e2] at hsum
  have hle : ∀ s, #(𝒯.filter fun T => s ∈ V ∧ support s ⊆ T) ≤
      #(𝒯.filter fun T => s ∈ V ∧ Disjoint (support s) T) := by
    intro s
    by_cases hs : s ∈ V
    · simp only [hs, true_and]
      exact card_filter_superset_le _ hkn
    · simp [hs]
  by_contra hlt
  have hW : (support v).Nonempty := ne_empty_iff_nonempty.1 (support_eq_empty.not.2 hv0)
  have hvlt : #(𝒯.filter fun T => v ∈ V ∧ support v ⊆ T) <
      #(𝒯.filter fun T => v ∈ V ∧ Disjoint (support v) T) := by
    simp only [hv, true_and]
    refine card_filter_superset_lt hkn hW ?_
    simp only [weight] at hlt
    omega
  exact absurd hsum (ne_of_lt (sum_lt_sum (fun s _ => hle s) ⟨v, mem_univ _, hvlt⟩))

/-- **Quantum MDS codes are pure** (Rains): under the hypotheses of `weight_ge_of_mds`, no
nonzero vector of `V^⊥` has weight below `d`. -/
theorem pure_of_mds (V : Submodule K (Symp ι K)) (hiso : V ≤ dual V) {d : ℕ}
    (hdim : finrank K V = 2 * (d - 1)) (hn : 2 * d ≤ Fintype.card ι + 1)
    (hdist : ∀ x ∈ dual V, weight x < d → x ∈ V) {x : Symp ι K} (hx : x ∈ dual V)
    (hx0 : x ≠ 0) : d ≤ weight x := by
  by_contra h
  push Not at h
  have := weight_ge_of_mds V hiso hdim hn hdist (hdist x hx h) hx0
  omega

omit [Finite K] in
variable [Fintype K] in
/-- **The quantum MDS length bound**, without assuming purity: if `V` is isotropic of dimension
`2(d - 1)`, `d ≥ 3`, `2d ≤ n + 1`, and every vector of `V^⊥` of weight below `d` lies in `V`, then
`n ≤ q² + d - 2`. -/
theorem card_le_of_isMDS (V : Submodule K (Symp ι K)) (hiso : V ≤ dual V) {d : ℕ}
    (hd : 3 ≤ d) (hdim : finrank K V = 2 * (d - 1)) (hn : 2 * d ≤ Fintype.card ι + 1)
    (hdist : ∀ x ∈ dual V, weight x < d → x ∈ V) :
    Fintype.card ι ≤ Fintype.card K ^ 2 + d - 2 :=
  card_le_of_mds V hd hdim fun _ hx hx0 => pure_of_mds V hiso hdim hn hdist hx hx0

end Symp

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι]

/-- **Quantum MDS `GF(q)` stabilizer codes are pure.** A true `[[n, k, d]]_q` code with `k ≥ 1`,
`k + 2d = n + 2` and distance at least `d` has no nonzero normalizer element of weight below
`d`, and every nonzero stabilizer element has weight at least `n - d + 2`. -/
theorem pure_of_mds (S : FieldStabCode p F ι) (hS : S.IsTrue) {d : ℕ}
    (hk : 1 ≤ S.numLogicalF hS) (hmds : S.numLogicalF hS + 2 * d = Fintype.card ι + 2)
    (h : S.DistGE d) :
    (∀ v ∈ Symp.traceDual p S.hat, v ≠ 0 → d ≤ Symp.weight v) ∧
      ∀ v ∈ S.hat, v ≠ 0 → Fintype.card ι + 2 ≤ Symp.weight v + d := by
  have hiso := S.isIsotropic_hatF hS
  have h1 := hiso.finrank_le
  simp only [numLogicalF, rankF] at hmds hk
  have hdim : finrank F (S.hatF hS) = 2 * (d - 1) := by omega
  have hn : 2 * d ≤ Fintype.card ι + 1 := by omega
  have hdist : ∀ x ∈ Symp.dual (S.hatF hS), Symp.weight x < d → x ∈ S.hatF hS := by
    intro x hx hw
    refine distGE_iff_symp.1 h x ?_ hw
    rw [traceDual_hat_of_isTrue S hS]
    exact hx
  refine ⟨fun v hv hv0 => ?_, fun v hv hv0 => Symp.weight_ge_of_mds _ hiso hdim hn hdist hv hv0⟩
  rw [traceDual_hat_of_isTrue S hS] at hv
  exact Symp.pure_of_mds _ hiso hdim hn hdist hv hv0

omit [Finite F] in
variable [Fintype F] in
/-- **The quantum MDS length bound for `GF(q)` stabilizer codes.** A true `[[n, k, d]]_q` code
with `k ≥ 1`, `k + 2d = n + 2`, distance at least `d` and `d ≥ 3` has `n ≤ q² + d - 2`. -/
theorem card_le_of_isMDS (S : FieldStabCode p F ι) (hS : S.IsTrue) {d : ℕ} (hd : 3 ≤ d)
    (hk : 1 ≤ S.numLogicalF hS) (hmds : S.numLogicalF hS + 2 * d = Fintype.card ι + 2)
    (h : S.DistGE d) : Fintype.card ι ≤ Fintype.card F ^ 2 + d - 2 :=
  S.card_le_of_mds hS hd hmds (S.pure_of_mds hS hk hmds h).1

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] [Algebra (ZMod 2) F] {ι : Type*}
  [Fintype ι]

/-- **Quantum MDS `GF(2^m)` stabilizer codes are pure.** -/
theorem pure_of_mds (S : EvenFieldStabCode F ι) (hS : S.IsTrue) {d : ℕ}
    (hk : 1 ≤ S.numLogicalF hS) (hmds : S.numLogicalF hS + 2 * d = Fintype.card ι + 2)
    (h : S.DistGE d) :
    (∀ v ∈ Symp.traceDual 2 S.hat, v ≠ 0 → d ≤ Symp.weight v) ∧
      ∀ v ∈ S.hat, v ≠ 0 → Fintype.card ι + 2 ≤ Symp.weight v + d := by
  have hiso := S.isIsotropic_hatF hS
  have h1 := hiso.finrank_le
  simp only [numLogicalF, rankF] at hmds hk
  have hdim : finrank F (S.hatF hS) = 2 * (d - 1) := by omega
  have hn : 2 * d ≤ Fintype.card ι + 1 := by omega
  have hdist : ∀ x ∈ Symp.dual (S.hatF hS), Symp.weight x < d → x ∈ S.hatF hS := by
    intro x hx hw
    refine distGE_iff_symp.1 h x ?_ hw
    rw [traceDual_hat_of_isTrue S hS]
    exact hx
  refine ⟨fun v hv hv0 => ?_, fun v hv hv0 => Symp.weight_ge_of_mds _ hiso hdim hn hdist hv hv0⟩
  rw [traceDual_hat_of_isTrue S hS] at hv
  exact Symp.pure_of_mds _ hiso hdim hn hdist hv hv0

omit [Finite F] in
variable [Fintype F] in
/-- **The quantum MDS length bound for `GF(2^m)` stabilizer codes.** -/
theorem card_le_of_isMDS (S : EvenFieldStabCode F ι) (hS : S.IsTrue) {d : ℕ} (hd : 3 ≤ d)
    (hk : 1 ≤ S.numLogicalF hS) (hmds : S.numLogicalF hS + 2 * d = Fintype.card ι + 2)
    (h : S.DistGE d) : Fintype.card ι ≤ Fintype.card F ^ 2 + d - 2 := by
  have hiso := S.isIsotropic_hatF hS
  have h1 := hiso.finrank_le
  have hmds' := hmds
  have hk' := hk
  simp only [numLogicalF, rankF] at hmds' hk'
  refine Symp.card_le_of_isMDS (S.hatF hS) hiso hd (by omega) (by omega) fun x hx hw => ?_
  refine distGE_iff_symp.1 h x ?_ hw
  rw [traceDual_hat_of_isTrue S hS]
  exact hx

end EvenFieldStabCode
