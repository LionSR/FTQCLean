/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Hamiltonian
import FTQCLean.FT.Counting.Peierls.Decoders
import FTQCLean.FT.Noise.TailBounds.EventProb

/-!
# Posterior probabilities of error classes as ratios of partition functions

Errors are binary words `e : ι → F2` with independent bits: bit `i` is `1` with probability `r i`.
Two errors are equivalent when they differ by an element of the image of a homomorphism
`∂ : G → (ι → F2)` from a finite group, for instance by a product of stabilizer generators. Give
every bit the coupling `K i = ½ log ((1 - r i) / r i)`, so that `e^{-2 K i} = r i / (1 - r i)` (the
Nishimori line), and let

`Z(e) = ∑_{σ ∈ G} exp (∑ i, K i (-1)^{e i + (∂ σ) i})`

be the partition function of a spin model whose spin configurations are the elements `σ` of `G`
and whose interaction terms have the random signs `(-1)^{e i}`. This file proves, for every such
`∂`:

* the probability of the class of `e` is a constant times `Z(e)`, with the constant
  `∏ √(r i (1 - r i)) / |ker ∂|` (`cosetProb_range_eq_signedPartition`);
* if the errors with the syndrome of `e` form the classes of `e + ℓ w`, for a finite list `ℓ` of
  representatives, then the conditional probability of the class of `e + ℓ w`, given the syndrome,
  is `Z(e + ℓ w) / ∑ w', Z(e + ℓ w')` (`posterior_eq_ratio`);
* the probability of success of the maximum-likelihood decoder is the average of
  `max_w Z(e + ℓ w) / ∑ w', Z(e + ℓ w')` over the random signs `e`
  (`succProb_eq_sum_of_isMaxLikelihood`).

For the phase flips of a CSS code the spins are the `Z` checks. For a code with one logical qubit,
such as the surface code, there are two classes for every syndrome, and the conditional probability
of a logical error is `Z(e + ℓ) / (Z(e) + Z(e + ℓ))` (`CSSCode.posterior_logical_eq`,
`surfaceCode_posterior_logical_eq`): this is the random-bond Ising model of the surface code with
perfect syndrome measurements. The toric code and the version with faulty syndrome bits are in
`FTQCLean.FT.Counting.Toric.GaugeModel`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 17.3.5 (the remark on perfect syndrome measurements); the identities are those of
E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*,
J. Math. Phys. 43 (2002).

## Main definitions

* `Nishimori.signedPartition`: the partition function `Z(e)`.

## Main statements

* `Nishimori.cosetProb_range_eq_signedPartition`
* `CosetDecoding.synProb_eq_sum_cosetProb`, `CosetDecoding.posterior_eq_ratio`,
  `CosetDecoding.succProb_eq_sum_of_isMaxLikelihood`
* `CSSCode.posterior_logical_eq`, `surfaceCode_posterior_logical_eq`
-/

open Finset Matrix

/-! ### Conditional probabilities of the classes of a syndrome -/

namespace CosetDecoding

variable {V Syn W : Type*} [AddCommGroup V] [Fintype V] [Fintype W] {S N : AddSubgroup V}
  {σ : V → Syn} {p : V → ℝ}

/-- If the classes `ℓ w + S` partition `N`, then the probability of the syndrome of `v` is the sum
of the probabilities of the classes `v + ℓ w + S`. -/
theorem synProb_eq_sum_cosetProb (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) {ℓ : W → V}
    (hℓ : ∀ n, n ∈ N → ∃! w, n - ℓ w ∈ S) (hN : ∀ w s, s ∈ S → ℓ w + s ∈ N) (v : V) :
    synProb σ p (σ v) = ∑ w, cosetProb S p (v + ℓ w) := by
  classical
  unfold synProb cosetProb
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [hσ, ← sub_sub]
  split_ifs with he
  · obtain ⟨w, hw, huniq⟩ := hℓ _ he
    rw [sum_eq_single w (fun w' _ hne => ite_eq_right fun h => hne (huniq w' h))
      fun h => absurd (mem_univ w) h, ite_eq_left hw]
  · refine (sum_eq_zero fun w _ => ite_eq_right fun h => he ?_).symm
    simpa using hN w _ h

/-- **Posterior probabilities as ratios.** Suppose that the probability of every class is a fixed
constant times a function `Z` of a representative. Then the conditional probability of the class
`v + ℓ w + S`, given the syndrome of `v`, is `Z (v + ℓ w)` divided by the sum of `Z` over all the
classes with this syndrome. -/
theorem posterior_eq_ratio (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) {ℓ : W → V}
    (hℓ : ∀ n, n ∈ N → ∃! w, n - ℓ w ∈ S) (hN : ∀ w s, s ∈ S → ℓ w + s ∈ N) {Z : V → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hZ : ∀ v, cosetProb S p v = c * Z v) (v : V) (w : W) :
    synSuccProb S σ p (fun _ => v + ℓ w) (σ v) / synProb σ p (σ v) =
      Z (v + ℓ w) / ∑ w', Z (v + ℓ w') := by
  have hSN : S ≤ N := fun s hs => by
    have h0 := N.sub_mem (hN w s hs) (hN w 0 S.zero_mem)
    simpa using h0
  have hw : σ (v + ℓ w) = σ v := (hσ _ _).2 (by simpa using hN w 0 S.zero_mem)
  rw [synSuccProb_eq_cosetProb (Q := fun _ => v + ℓ w) hσ hSN hw,
    synProb_eq_sum_cosetProb hσ hℓ hN, hZ]
  simp only [hZ, ← mul_sum]
  exact mul_div_mul_left _ _ hc

/-- **Maximum-likelihood decoding as an average over random signs.** Under the assumptions of
`posterior_eq_ratio`, the probability of success of a maximum-likelihood decoder is the average
over the error `v` of the largest of the ratios `Z (v + ℓ w) / ∑ w', Z (v + ℓ w')`. -/
theorem succProb_eq_sum_of_isMaxLikelihood [Finite Syn] [Nonempty W]
    (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) {ℓ : W → V}
    (hℓ : ∀ n, n ∈ N → ∃! w, n - ℓ w ∈ S) (hN : ∀ w s, s ∈ S → ℓ w + s ∈ N) {Z : V → ℝ} {c : ℝ}
    (hc : 0 < c) (hZ : ∀ v, cosetProb S p v = c * Z v) (hpos : ∀ v, 0 < Z v) {Q : Syn → V}
    (hQ : IsMaxLikelihood S σ p Q) :
    succProb S σ p Q = ∑ v, p v * ((⨆ w, Z (v + ℓ w)) / ∑ w', Z (v + ℓ w')) := by
  classical
  have := Fintype.ofFinite Syn
  have hSN : S ≤ N := fun s hs => by
    obtain ⟨w⟩ := ‹Nonempty W›
    have h0 := N.sub_mem (hN w s hs) (hN w 0 S.zero_mem)
    simpa using h0
  have hbdd : ∀ v, BddAbove (Set.range fun w => Z (v + ℓ w)) := fun v =>
    (Set.finite_range _).bddAbove
  have hsum : ∀ v, 0 < ∑ w', Z (v + ℓ w') := fun v => sum_pos (fun w _ => hpos _) univ_nonempty
  have hw : ∀ v w, σ (v + ℓ w) = σ v := fun v w =>
    (hσ _ _).2 (by simpa using hN w 0 S.zero_mem)
  -- the class of the correction is the best of the classes with the syndrome of `v`
  have key : ∀ v, synSuccProb S σ p Q (σ v) =
      synProb σ p (σ v) * ((⨆ w, Z (v + ℓ w)) / ∑ w', Z (v + ℓ w')) := by
    intro v
    obtain ⟨hs, hmax⟩ := hQ v
    rw [synSuccProb_eq_cosetProb hσ hSN hs, synProb_eq_sum_cosetProb hσ hℓ hN]
    obtain ⟨w₀, hw₀, -⟩ := hℓ _ ((hσ _ _).1 hs)
    have hQw : cosetProb S p (Q (σ v)) = c * Z (v + ℓ w₀) := by
      rw [← hZ]
      exact cosetProb_congr (by rwa [← sub_sub])
    have hsup : ⨆ w, Z (v + ℓ w) = Z (v + ℓ w₀) := by
      refine le_antisymm (ciSup_le fun w => ?_) (le_ciSup (hbdd v) w₀)
      have h := hmax _ (hw v w)
      rw [hQw, hZ] at h
      exact le_of_mul_le_mul_left h hc
    rw [hQw, hsup]
    simp only [hZ, ← mul_sum]
    field_simp [(hsum v).ne']
  rw [succProb_eq_sum_synSuccProb]
  -- the ratio depends only on the syndrome
  have hratio : ∀ s, synSuccProb S σ p Q s = ∑ v, if σ v = s then
      p v * ((⨆ w, Z (v + ℓ w)) / ∑ w', Z (v + ℓ w')) else 0 := by
    intro s
    by_cases hs : ∃ v, σ v = s
    · obtain ⟨v, rfl⟩ := hs
      have hP : ∀ u, σ u = σ v → synProb σ p (σ v) ≠ 0 →
          (⨆ w, Z (u + ℓ w)) / ∑ w', Z (u + ℓ w') = (⨆ w, Z (v + ℓ w)) / ∑ w', Z (v + ℓ w') := by
        intro u hu h0
        have h1 := key u
        rw [hu, key v] at h1
        exact (mul_left_cancel₀ h0 h1).symm
      have h0 : synProb σ p (σ v) ≠ 0 := by
        rw [synProb_eq_sum_cosetProb hσ hℓ hN]
        simp only [hZ, ← mul_sum]
        exact (mul_pos hc (hsum v)).ne'
      rw [key v, synProb, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : σ u = σ v
      · simp only [hu, ↓reduceIte, hP u hu h0]
      · simp only [hu, ↓reduceIte, zero_mul]
    · push Not at hs
      rw [synSuccProb_eq_zero_of_forall_ne hs]
      exact (sum_eq_zero fun v _ => ite_eq_right fun h => absurd h (hs v)).symm
  simp only [hratio]
  rw [sum_comm]
  simp

end CosetDecoding

/-! ### The spin model of a boundary map -/

namespace Nishimori

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]

/-- The partition function `∑_σ exp (∑ i, K i (-1)^{e i + (∂ σ) i})` of the spin model with one
interaction term for every bit `i`, of strength `K i` and sign `(-1)^{e i}`. The configurations are
the elements of the group `G`, and the bit `(∂ σ) i` is the parity of the spins in the `i`-th
term. -/
noncomputable def signedPartition (K : ι → ℝ) (δ : G →+ (ι → F2)) (e : ι → F2) : ℝ :=
  ∑ σ, Real.exp (∑ i, K i * (-1 : ℝ) ^ ((e + δ σ) i).val)

theorem signedPartition_pos (K : ι → ℝ) (δ : G →+ (ι → F2)) (e : ι → F2) :
    0 < signedPartition K δ e :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- Equivalent signs have the same partition function (gauge invariance of the disorder). -/
theorem signedPartition_add (K : ι → ℝ) (δ : G →+ (ι → F2)) (e : ι → F2) (τ : G) :
    signedPartition K δ (e + δ τ) = signedPartition K δ e := by
  unfold signedPartition
  rw [← Equiv.sum_comp (Equiv.addLeft τ) fun σ => Real.exp (∑ i, K i *
    (-1 : ℝ) ^ ((e + δ σ) i).val)]
  simp only [Equiv.coe_addLeft, map_add, add_assoc]

variable [DecidableEq ι]

/-- The probability of a word with independent bits, as a product over the bits. -/
theorem faultWeight_support (r : ι → ℝ) (e : ι → F2) :
    faultWeight r (F2.support e) = ∏ i, if e i = 1 then r i else 1 - r i := by
  rw [faultWeight, prod_ite]
  congr 1
  · refine prod_congr ?_ fun _ _ => rfl
    ext i
    rw [F2.mem_support_iff_eq_one, mem_filter, and_iff_right (mem_univ i)]
  · refine prod_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_compl, F2.mem_support_iff_eq_one, mem_filter, and_iff_right (mem_univ i)]

/-- On the Nishimori line the probability of a word is a Boltzmann weight. -/
theorem faultWeight_support_eq_exp {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (e : ι → F2) :
    faultWeight r (F2.support e) = (∏ i, Real.sqrt (r i * (1 - r i))) *
      Real.exp (∑ i, Toric.nishimoriBeta (r i) * (-1 : ℝ) ^ (e i).val) := by
  rw [faultWeight_support, prod_congr rfl fun i _ => Toric.bond_weight (hr0 i) (hr1 i) (e i),
    prod_mul_distrib, Real.exp_sum]

omit [DecidableEq ι] [Fintype ι] in
/-- Summing a function over the image of a homomorphism, every point counted once for each element
of the kernel. -/
theorem sum_comp_hom {H : Type*} [AddCommGroup H] [Fintype H] (δ : G →+ H)
    [DecidablePred (· ∈ δ.range)] (g : H → ℝ) :
    ∑ σ, g (δ σ) = Nat.card δ.ker * ∑ h, if h ∈ δ.range then g h else 0 := by
  classical
  rw [← sum_fiberwise univ δ, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul]
  split_ifs with hh
  · congr 2
    obtain ⟨τ, rfl⟩ := hh
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_equiv (Equiv.subRight τ) fun σ => ?_
    simp [AddMonoidHom.mem_ker, sub_eq_zero]
  · rw [filter_eq_empty_iff.2 fun σ _ hσ => hh ⟨σ, hσ⟩]
    simp

/-- **The probability of an error class is a partition function.** Let the bits be independent with
rates `0 < r i < 1`. The probability of the class of `e` modulo the image of `δ` is
`∏ √(r i (1 - r i)) / |ker δ|` times the partition function with the signs `(-1)^{e i}`, at the
couplings `K i` with `e^{-2 K i} = r i / (1 - r i)`. -/
theorem cosetProb_range_eq_signedPartition {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (δ : G →+ (ι → F2)) (e : ι → F2) :
    CosetDecoding.cosetProb δ.range (fun x => faultWeight r (F2.support x)) e =
      (∏ i, Real.sqrt (r i * (1 - r i))) / Nat.card δ.ker *
        signedPartition (fun i => Toric.nishimoriBeta (r i)) δ e := by
  classical
  have hk : (Nat.card δ.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 := sum_comp_hom δ fun x => faultWeight r (F2.support (e + x))
  have h2 : CosetDecoding.cosetProb δ.range (fun x => faultWeight r (F2.support x)) e =
      ∑ x, if x ∈ δ.range then faultWeight r (F2.support (e + x)) else 0 := by
    rw [CosetDecoding.cosetProb, ← Equiv.sum_comp (Equiv.addLeft e)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [h2, div_mul_eq_mul_div, eq_div_iff hk, mul_comm, ← h1, signedPartition, mul_sum]
  exact sum_congr rfl fun σ _ => faultWeight_support_eq_exp hr0 hr1 _

omit [Fintype G] [DecidableEq ι] in
theorem const_pos [Finite G] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (δ : G →+ (ι → F2)) : 0 < (∏ i, Real.sqrt (r i * (1 - r i))) / Nat.card δ.ker :=
  div_pos (prod_pos fun i _ => Real.sqrt_pos.2 (mul_pos (hr0 i) (sub_pos.2 (hr1 i))))
    (Nat.cast_pos.2 Nat.card_pos)

end Nishimori

/-! ### Codes with one logical qubit, and the surface code -/

namespace CSSCode

variable {ι ρX ρZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρX] [Fintype ρZ]

/-- The product of the `Z` checks selected by a word, as a homomorphism. -/
def zCheckHom (HZ : Matrix ρZ ι F2) : (ρZ → F2) →+ (ι → F2) where
  toFun a := a ᵥ* HZ
  map_zero' := zero_vecMul HZ
  map_add' a b := add_vecMul HZ a b

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem zCheckHom_apply (HZ : Matrix ρZ ι F2) (a : ρZ → F2) :
    zCheckHom HZ a = a ᵥ* HZ := rfl

omit [DecidableEq ι] in
theorem zCheckHom_range (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) :
    (zCheckHom HZ).range = (ofCheck HX HZ h).C_Z.toAddSubgroup := by
  ext x
  rw [Submodule.mem_toAddSubgroup, ofCheck_C_Z, LinearCode.mem_ofGenerator]
  rfl

/-- **Phase flips of a code with one logical qubit.** Let `ℓ` be a logical `Z` operator of a CSS
code that encodes one qubit, and let the qubits suffer independent phase flips with rates
`0 < r i < 1`. Among the errors with the syndrome of `e`, the conditional probability of the class
of `e` is `Z(e) / (Z(e) + Z(e + ℓ))`, where `Z` is the partition function of the spin model with
one spin for every `Z` check and one interaction term, of sign `(-1)^{e i}`, for every qubit. -/
theorem posterior_logical_eq [DecidableEq ρZ] (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0)
    (hk : (ofCheck HX HZ h).toStabCode.numLogical = 1) {ℓ : ι → F2} (hℓ : HX *ᵥ ℓ = 0)
    (hℓZ : ℓ ∉ (ofCheck HX HZ h).C_Z) {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (e : ι → F2) :
    CosetDecoding.synSuccProb (ofCheck HX HZ h).C_Z.toAddSubgroup (HX *ᵥ ·)
        (fun x => faultWeight r (F2.support x)) (fun _ => e) (HX *ᵥ e) /
      CosetDecoding.synProb (HX *ᵥ ·) (fun x => faultWeight r (F2.support x)) (HX *ᵥ e) =
    Nishimori.signedPartition (fun i => Toric.nishimoriBeta (r i)) (zCheckHom HZ) e /
      (Nishimori.signedPartition (fun i => Toric.nishimoriBeta (r i)) (zCheckHom HZ) e +
        Nishimori.signedPartition (fun i => Toric.nishimoriBeta (r i)) (zCheckHom HZ) (e + ℓ)) := by
  classical
  set C := ofCheck HX HZ h
  have hdual : ∀ x, x ∈ C.C_X.dual ↔ HX *ᵥ x = 0 := fun x => by
    rw [show C.C_X = _ from ofCheck_C_X HX HZ h, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
  -- the cycles are spanned by the stabilizers and `ℓ`
  have hle : C.C_Z ⊔ Submodule.span F2 {ℓ} ≤ C.C_X.dual :=
    sup_le C.C_Z_le_C_X_dual ((Submodule.span_singleton_le_iff_mem _ _).2 ((hdual ℓ).2 hℓ))
  have hlt : C.C_Z < C.C_Z ⊔ Submodule.span F2 {ℓ} :=
    lt_of_le_of_ne le_sup_left fun heq => hℓZ <| by
      rw [heq]
      exact (le_sup_right : _ ≤ C.C_Z ⊔ Submodule.span F2 {ℓ})
        (Submodule.mem_span_singleton_self ℓ)
  have hrank := Submodule.finrank_lt_finrank_of_lt hlt
  have h1 := C.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank C.C_X
  have heq : C.C_Z ⊔ Submodule.span F2 {ℓ} = C.C_X.dual :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hσ : ∀ u v : ι → F2, HX *ᵥ u = HX *ᵥ v ↔ u - v ∈ C.C_X.dual.toAddSubgroup := fun u v => by
    rw [Submodule.mem_toAddSubgroup, hdual, mulVec_sub, sub_eq_zero]
  have key := CosetDecoding.posterior_eq_ratio (S := C.C_Z.toAddSubgroup)
    (N := C.C_X.dual.toAddSubgroup) (σ := (HX *ᵥ ·)) (W := F2)
    (p := fun x => faultWeight r (F2.support x)) hσ (ℓ := fun w => w • ℓ) ?_ ?_
    (Nishimori.const_pos hr0 hr1 (zCheckHom HZ)).ne'
    (fun v => by
      rw [← zCheckHom_range HX HZ h]
      exact Nishimori.cosetProb_range_eq_signedPartition hr0 hr1 _ v) e 0
  · rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)] at key
    simpa only [zero_smul, add_zero, one_smul] using key
  · intro n hn
    rw [Submodule.mem_toAddSubgroup, ← heq, Submodule.mem_sup] at hn
    obtain ⟨s, hs, y, hy, rfl⟩ := hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨c, by simpa using hs, fun c' hc' => ?_⟩
    by_contra hne
    have h3 : (c - c') • ℓ ∈ C.C_Z := by
      have h4 := C.C_Z.sub_mem hc' hs
      rwa [show s + c • ℓ - c' • ℓ - s = (c - c') • ℓ by rw [sub_smul]; abel] at h4
    rw [F2.eq_one_of_ne_zero (sub_ne_zero.2 (Ne.symm hne)), one_smul] at h3
    exact hℓZ h3
  · intro w s hs
    exact C.C_X.dual.add_mem (C.C_X.dual.smul_mem w ((hdual ℓ).2 hℓ)) (C.C_Z_le_C_X_dual hs)

end CSSCode

/-- **The surface code with perfect syndrome measurements and the random-bond Ising model.** Let
`ℓ` be a logical `Z` operator of the surface code and let the qubits suffer independent phase flips
of rate `0 < p < 1`. Among the errors with the syndrome of `e`, the conditional probability of the
class of `e` is `Z(e) / (Z(e) + Z(e + ℓ))`, where `Z` is the partition function of the Ising model
with a spin on every face and a bond of sign `(-1)^{e i}` on every edge, at the inverse temperature
`β` with `e^{-2 β} = p / (1 - p)`. An edge of the smooth boundary has only one face, so its bond is
a field on one spin. -/
theorem surfaceCode_posterior_logical_eq (m : ℕ)
    {ℓ : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m) → F2}
    (hℓ : hgpHX (openRepCheck m) (openRepCheck m) *ᵥ ℓ = 0) (hℓZ : ℓ ∉ (surfaceCode m).C_Z)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (e : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m) → F2) :
    CosetDecoding.synSuccProb (surfaceCode m).C_Z.toAddSubgroup
        (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ ·)
        (fun x => faultWeight (fun _ => p) (F2.support x)) (fun _ => e)
        (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ e) /
      CosetDecoding.synProb (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ ·)
        (fun x => faultWeight (fun _ => p) (F2.support x))
        (hgpHX (openRepCheck m) (openRepCheck m) *ᵥ e) =
    Nishimori.signedPartition (fun _ => Toric.nishimoriBeta p)
        (CSSCode.zCheckHom (hgpHZ (openRepCheck m) (openRepCheck m))) e /
      (Nishimori.signedPartition (fun _ => Toric.nishimoriBeta p)
          (CSSCode.zCheckHom (hgpHZ (openRepCheck m) (openRepCheck m))) e +
        Nishimori.signedPartition (fun _ => Toric.nishimoriBeta p)
          (CSSCode.zCheckHom (hgpHZ (openRepCheck m) (openRepCheck m))) (e + ℓ)) :=
  CSSCode.posterior_logical_eq _ _ (hgpHX_mul_hgpHZ_transpose _ _) (numLogical_surfaceCode m)
    hℓ hℓZ (fun _ => hp0) (fun _ => hp1) e
