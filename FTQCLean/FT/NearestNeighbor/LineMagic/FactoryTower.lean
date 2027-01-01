/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryInput
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryRates
import FTQCLean.FT.Threshold.AGP.Grid.WordSize

/-!
# A circuit with distillation at the bottom of a tower with injection

A circuit with magic slots that has the outcome distribution `P` except with probability `δ`, if
its raw states are bad with a local stochastic rate `ω'` (`BS5Fac.FCirc.Reaches`), runs at the
bottom of the `[[25, 1, 5]]` tower in which every qubit is injected at every level
(`BS5Inj.jlevel`). If the faults of the level `n` depend causally on the decoded outcomes, and have
the rate `ω` at the first waits of the register and the rate `c` at the other locations, then the
outcome distribution of the level is within `|L| p_th (c / p_th) ^ (3 ^ n) + δ` of `P`, provided
that `ω + 99 c ≤ ω'` and `C(5785, 3) c² ≤ 1/2` (`BS5Fac.FCirc.statDist_jcn_le`). So the rate of an
injected state can be much larger than the threshold `p_th` of the code.

The size of the circuit grows by a constant factor for every round of distillation
(`BS5Fac.FCirc.exists_size_purified_le`) and for every level (`BS5Inj.card_jlevel_le`).

## Main statements

* `BS5Fac.FCirc.sum_recDistI_pauli`: Pauli operators on the input that leave a tolerated set of bad
  slots do not change the outcome distribution.
* `BS5Fac.FCirc.statDist_jcn_le`: **the failure probability of the tower with distillation.**
* `BS5Fac.FCirc.reaches_purified_zero`, `BS5Fac.FCirc.Reaches.bornLaw_toU`: with exact magic states
  there is no error.
* `BS5Fac.FCirc.size_retry_le`, `BS5Fac.FCirc.exists_size_purified_le`,
  `BS5Inj.card_jlevel_le`: the sizes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 13.4 and 14.4.
-/

open Finset Matrix
open CSSTower (Fault pmat toF)
open CSSInput (recDistI rebase)
open BS5Tower (UCirc ugood_level0)
open BS5Inj (MagicU jlevel jgood_level kC cR ωR)
open BS5Causal (jcn credTo credTo_out rate_credTo causal_wl_const CausalG)

namespace BS5Fac

namespace FCirc

variable {Out : Type}

/-! ### Pauli operators that the circuit tolerates -/

section Pauli

variable [DecidableEq Out] {F : FCirc Out} {𝔅 : Finset F.S → Prop} {P : Out → ℝ}

/-- **Pauli operators on the input that leave a tolerated set of bad slots** do not change the
outcome distribution: on the qubits that are not slots the circuit starts with a preparation. -/
theorem sum_recDistI_pauli (hF : F.WF) (hT : F.Tol 𝔅 P) {B : Finset F.S} (hB : 𝔅 B)
    (a b : (F.toU hF).C.Q → Bool)
    (hab : ∀ s, s ∉ B → a (F.sq s) = false ∧ b (F.sq s) = false) (y : Out) :
    ∑ κ, (if (F.toU hF).C.readout κ = y then recDistI (rebase (F.toU hF).C ((F.toU hF).bas κ))
      (pmat (toF a) (toF b) * (F.toU hF).ρ * (pmat (toF a) (toF b))ᴴ) 0 κ else 0) = P y := by
  set w := F.pauliW a b F.w0
  have h1 : F.lawOn (fun _ => false) w y = P y * ∑ σ, ‖F.inVec w σ‖ ^ 2 :=
    hT B hB (fun _ => false) w
      (fun s hs => FCirc.pauliW_of_eq_false _ _ (hab s hs).1 (hab s hs).2) y
  have hn : ∑ σ, ‖F.inVec w σ‖ ^ 2 = 1 := by
    rw [sum_norm_inVec_sq, ← sum_norm_inVec_w0_sq F, sum_norm_inVec_sq]
    exact prod_congr rfl fun s _ => sum_norm_pauliW_sq _ _ _ _ s
  rw [hn, mul_one] at h1
  rw [← h1, ← sum_recDistI_toU F hF]
  refine sum_congr rfl fun κ _ => if_congr Iff.rfl ?_ rfl
  refine Eq.trans ?_ ((congrArg (fun v => recDistI (rebase (F.toU hF).C ((F.toU hF).bas κ))
    (vecMulVec v (star v)) 0 κ) (pmat_mulVec_inVec F a b F.w0)).trans ?_)
  · exact congrArg (fun ρ => recDistI (rebase (F.toU hF).C ((F.toU hF).bas κ)) ρ 0 κ)
      (mul_vecMulVec_star_mul_conjTranspose _ _)
  · exact recDistI_pauli_firstPrep (rebase (F.toU hF).C ((F.toU hF).bas κ))
      (F.offSlots a) (F.offSlots b) (fun q hq => hF.fresh q (hq.elim (notMem_of_offSlots _)
        (notMem_of_offSlots _))) (F.inVec w) κ

/-- **Faults on the input waits** that leave a tolerated set of bad slots. -/
theorem faultLaw_toU_withWaits (hF : F.WF) (hT : F.Tol 𝔅 P) {B : Finset F.S} (hB : 𝔅 B)
    (G : (F.toU hF).withWaits.C.L → Fault) (hG : ∀ l, G (.inl l) = 0)
    (hs : ∀ s, s ∉ B → G (.inr (F.sq s)) = 0) (y : Out) :
    (F.toU hF).withWaits.faultLaw G y = P y := by
  refine (faultLaw_withWaits (F.toU hF) (ψ := F.inVec F.w0) rfl G hG y).trans
    (Eq.trans ?_ (sum_recDistI_pauli hF hT hB (waitX (F.toU hF) G) (waitZ (F.toU hF) G)
      (fun s h => ?_) y))
  · exact sum_congr rfl fun κ _ => if_congr Iff.rfl (congrArg (fun ρ => recDistI
      (rebase (F.toU hF).C ((F.toU hF).bas κ)) ρ 0 κ)
        (mul_vecMulVec_star_mul_conjTranspose _ _).symm) rfl
  · constructor
    · change (G (.inr (F.sq s))).1.1.1 = false
      rw [hs s h]
      rfl
    · change (G (.inr (F.sq s))).2.1.1 = false
      rw [hs s h]
      rfl

end Pauli

end FCirc

/-- **The law of the level `0`** with faults that do not depend on the outcomes. -/
theorem lawG_jlevel_zero {Out : Type} [DecidableEq Out] {A : UCirc Out} (M : MagicU A)
    (G : A.C.L → Fault) : (jlevel M 0).lv.lawG (fun _ => G) = A.faultLaw G := by
  change (BS5Tower.ulevel0 A).lawG (fun _ => G) = _
  refine (BS5Tower.ULevel.lawG_const (ugood_level0 A) G).trans ?_
  have hd : ∀ ρ, (BS5Tower.ulevel0 A).dec ρ = ρ := fun ρ =>
    ((BS5Tower.ULevel.roK_eq_iff (ugood_level0 A) ρ ρ).mp rfl).symm
  funext x
  unfold BS5Tower.ULevel.physLaw UCirc.faultLaw
  refine sum_congr rfl fun ρ _ => ?_
  rw [hd]
  rfl

section Weights

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The places with a hit under an injective map are local stochastic. -/
theorem isLocalStochastic_preimage {w : Finset α → ℝ} {p : α → ℝ} (h : IsLocalStochastic w p)
    {f : β → α} (hf : Function.Injective f) : IsLocalStochastic
      (fun Ψ => ∑ Φ with ({b | f b ∈ Φ} : Finset β) = Ψ, w Φ) (p ∘ f) := by
  refine isLocalStochastic_image h (fun Φ => {b | f b ∈ Φ}) fun S => ?_
  have h1 := h.sum_superset_le (S.image f)
  rw [prod_image fun s _ s' _ hs => hf hs] at h1
  refine le_of_eq_of_le (sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl) h1
  rw [image_subset_iff]
  exact forall₂_congr fun s _ => mem_filter.trans (and_iff_right (mem_univ _))

/-- The probability of a fault at a location of the left kind. -/
theorem sum_exists_inl_le {w : Finset (α ⊕ β) → ℝ} {p : α ⊕ β → ℝ} (h : IsLocalStochastic w p)
    {q : ℝ} (hq : ∀ a, p (.inl a) ≤ q) :
    ∑ Φ with ∃ a, Sum.inl a ∈ Φ, w Φ ≤ Fintype.card α * q := by
  refine (h.sum_le_sum_of_exists_subset _ (univ.image fun a : α => {.inl a})
    fun Φ hΦ => ?_).trans ?_
  · obtain ⟨l, hl⟩ := hΦ
    exact ⟨{.inl l}, mem_image_of_mem _ (mem_univ _), singleton_subset_iff.mpr hl⟩
  · rw [sum_image fun l _ l' _ hl => Sum.inl_injective (singleton_injective hl)]
    refine (sum_le_card_nsmul _ _ q fun l _ => ?_).trans_eq (by rw [nsmul_eq_mul, card_univ])
    rw [prod_singleton]
    exact hq l

end Weights

/-- **Two kinds of failure**: if the realizations whose fault path has neither of two properties
have the outcome distribution `P`, the distance to `P` is at most the sum of the probabilities of
the two properties. -/
theorem statDist_out_le_add {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
    {N : NoisyCircuit Loc Ω} {I : Type*} [Fintype I] (ν : AdvNoise N I) {P : Ω → ℝ}
    (hP : IsProbDist P) (A B : Finset Loc → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ Φ, ¬ A Φ → ¬ B Φ → ∀ R : N.Real Φ, N.out R = P) :
    statDist ν.out P ≤ ∑ Φ with A Φ, ν.pathWeight Φ + ∑ Φ with B Φ, ν.pathWeight Φ := by
  refine (statDist_mixture_le ν.w_nonneg ν.w_sum (fun i => N.isProbDist_out (ν.real i)) hP
    (fun i => A (ν.path i) ∨ B (ν.path i)) fun i hi => ?_).trans ?_
  · rw [not_or] at hi
    exact h _ hi.1 hi.2 _
  · rw [ν.sum_pathWeight A, ν.sum_pathWeight B, sum_filter, sum_filter, sum_filter,
      ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h5 := ν.w_nonneg i
    by_cases hA : A (ν.path i) <;> by_cases hB : B (ν.path i) <;> simp [hA, hB, h5]

/-- **The probability of a bad set of hit places**: a family `𝔅` of sets of places that fails with
probability at most `δ` under every local stochastic weight of the rate `q` fails with at most this
probability for the places that an injective map hits. -/
theorem sum_not_preimage_le {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {w : Finset α → ℝ} {p : α → ℝ} (h : IsLocalStochastic w p) {g : γ → α}
    (hg : Function.Injective g) {q δ : ℝ} (hq : ∀ c, p (g c) ≤ q) (𝔅 : Finset γ → Prop)
    [DecidablePred 𝔅]
    (hδ : ∀ w : Finset γ → ℝ, IsLocalStochastic w (fun _ => q) → ∑ B with ¬ 𝔅 B, w B ≤ δ) :
    ∑ Φ with ¬ 𝔅 {c | g c ∈ Φ}, w Φ ≤ δ := by
  have h3 := hδ _ ((isLocalStochastic_preimage h hg).mono hq)
  rw [sum_fiberwise_eq_sum_filter] at h3
  exact le_of_eq_of_le (sum_congr (filter_congr fun Φ _ => by simp) fun _ _ => rfl) h3

/-- **Failures of a circuit whose input passes places with a larger rate**: the locations of the
left kind fail with the rate `q`, and those of the right kind have the rate `ω'`. If the circuit has
the outcome distribution `P` for a family `𝔅` of sets of hit slots, which fails with probability
`δ`, then the distance to `P` is at most `|α| q + δ`. -/
theorem statDist_out_le_of_slots {α β γ Ω : Type} [Fintype α] [DecidableEq α] [Finite β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype Ω] {N : NoisyCircuit (α ⊕ β) Ω}
    {I : Type*} [Fintype I] (ν : AdvNoise N I) {P : Ω → ℝ} (hP : IsProbDist P) {q ω' δ : ℝ}
    (h1 : ∀ a, ν.rate (.inl a) ≤ q) (h2 : ∀ b, ν.rate (.inr b) ≤ ω') {f : γ → β}
    (hf : Function.Injective f) {𝔅 : Finset γ → Prop} [DecidablePred 𝔅]
    (hδ : ∀ w : Finset γ → ℝ, IsLocalStochastic w (fun _ => ω') → ∑ B with ¬ 𝔅 B, w B ≤ δ)
    (h : ∀ Φ, (∀ a, .inl a ∉ Φ) → ∀ B, 𝔅 B → (∀ c, c ∉ B → .inr (f c) ∉ Φ) →
      ∀ R : N.Real Φ, N.out R = P) :
    statDist ν.out P ≤ Fintype.card α * q + δ := by
  have := Fintype.ofFinite β
  have hls := ν.isLocalStochastic_pathWeight
  have h3 := sum_exists_inl_le hls h1
  have h4 := sum_not_preimage_le hls (g := fun c => Sum.inr (f c))
    (fun c c' hc => hf (Sum.inr_injective hc)) (fun c => h2 (f c)) 𝔅 hδ
  refine (statDist_out_le_add ν hP (fun Φ => ∃ a, Sum.inl a ∈ Φ)
    (fun Φ => ¬ 𝔅 {c | Sum.inr (f c) ∈ Φ}) fun Φ hA hB R => ?_).trans (add_le_add h3 h4)
  exact h Φ (not_exists.mp hA) _ (not_not.mp hB)
    (fun c hc hc' => hc (mem_filter.mpr ⟨mem_univ _, hc'⟩)) R

namespace FCirc

variable {Out : Type} [Fintype Out] [DecidableEq Out] {F : FCirc Out} {P : Out → ℝ}

/-- **The failure probability of a circuit with distillation**: the locations of the circuit fail
with the rate `q`, and the input waits have the rate `ω'`. -/
theorem statDist_jcn_zero_le {δ ω' q : ℝ} (hF : F.WF) (h : F.Reaches P (fun _ => ω') δ)
    (hP : IsProbDist P) {I : Type} [Fintype I]
    (ν₀ : AdvNoise (jcn (MagicU.waits (F.toU hF)) 0) I) (h4 : ∀ l : F.L, ν₀.rate (.inl l) ≤ q)
    (h3 : ∀ x : F.Q, ν₀.rate (.inr x) ≤ ω') :
    statDist ν₀.out P ≤ Fintype.card F.L * q + δ := by
  classical
  obtain ⟨-, 𝔅, hT, hδ⟩ := h
  refine statDist_out_le_of_slots (α := F.L) (β := F.Q) ν₀ hP h4 h3 F.sq_inj
    (𝔅 := 𝔅) (fun w hw => by convert hδ w hw) fun Φ hA B hB hs R => ?_
  have h7 : ∀ κ l, R.val κ (.inl l) = 0 := fun κ l => R.property.1 κ _ (hA l)
  have h8 : R.val = fun _ => R.val 0 := by
    funext κ l
    rcases l with l | x
    · exact (h7 κ l).trans (h7 0 l).symm
    · exact causal_wl_const (MagicU.waits (F.toU hF)) R.property.2.1 (r := x) (mem_univ _) κ 0
  change (jlevel (MagicU.waits (F.toU hF)) 0).lv.lawG R.val = P
  rw [h8]
  refine (lawG_jlevel_zero (MagicU.waits (F.toU hF)) _).trans ?_
  funext y
  exact faultLaw_toU_withWaits hF hT hB _ (h7 0) (fun s h => R.property.1 0 _ (hs s h)) y

/-- **The failure probability of the tower with distillation**: if a circuit with slots has the
outcome distribution `P` except with probability `δ` for raw states of the rate `ω'`, and the faults
of the level `n` have the rate `ω` at the first waits of the register and `c` at the other
locations, the outcome distribution of the level is within `|L| p_th (c / p_th) ^ (3 ^ n) + δ` of
`P`. -/
theorem statDist_jcn_le {δ ω' c ω : ℝ} (hF : F.WF) (h : F.Reaches P (fun _ => ω') δ)
    (hP : IsProbDist P) (hc : 0 ≤ c) (hω : 0 ≤ ω) (hK : kC * c ^ 2 ≤ 1 / 2)
    (hω' : ω + 99 * c ≤ ω') (n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (jcn (MagicU.waits (F.toU hF)) n) I)
    (hν : ∀ l, (∀ r ∈ (jlevel (MagicU.waits (F.toU hF)) n).R,
      l ≠ (jlevel (MagicU.waits (F.toU hF)) n).wl r) → ν.rate l ≤ c)
    (hν' : ∀ r ∈ (jlevel (MagicU.waits (F.toU hF)) n).R,
      ν.rate ((jlevel (MagicU.waits (F.toU hF)) n).wl r) ≤ ω) :
    statDist ν.out P ≤ Fintype.card F.L *
      (BS5Tower.towerThreshold * (c / BS5Tower.towerThreshold) ^ 3 ^ n) + δ := by
  obtain ⟨h1, h2⟩ := rate_credTo (MagicU.waits (F.toU hF)) n ν hc hω hν hν'
  rw [← credTo_out (MagicU.waits (F.toU hF)) n ν, ← BS5Inj.cR_eq]
  exact statDist_jcn_zero_le hF h hP _ (fun l => h1 _ fun r _ => Sum.inl_ne_inr)
    fun x => (h2 x (mem_univ _)).trans ((BS5Inj.ωR_le n ω hc hK).trans hω')

/-! ### Exact magic states -/

omit [Fintype Out] in
/-- **With exact magic states** the circuit behind the distillation has the outcome distribution
`P` without error. -/
theorem reaches_purified_zero (hF : F.WF) (hT : F.Tol (fun B => B = ∅) P) (r : ℕ) :
    (rounds r F).purified.Reaches P (fun _ => 0) 0 := by
  have h1 : (rounds r F).Reaches P (rates 0 0) 0 := by
    refine ⟨WF.rounds r hF, _, hT.rounds r, fun w hw => ?_⟩
    have h0 : ∑ B with ¬ badR r F B = ∅, w B ≤ 0 := (sum_eq_zero fun B hB => ?_).le
    · convert h0
    have hB' : B ≠ ∅ := fun h => (mem_filter.mp hB).2 (by rw [h, badR_empty])
    obtain ⟨s, hs⟩ := ne_empty_iff_nonempty.mp hB'
    refine le_antisymm ?_ (hw.nonneg B)
    refine (single_le_sum (f := w) (fun Φ _ => hw.nonneg Φ)
      (mem_filter.mpr ⟨mem_univ B, singleton_subset_iff.mpr hs⟩)).trans
        ((hw.sum_superset_le {s}).trans_eq ?_)
    rw [prod_singleton]
    cases (rounds r F).kind s <;> rfl
  have h2 : ∀ {G : FCirc Out}, G.Reaches P (rates 0 0) 0 →
      (G.retry FCirc.onlyA).Reaches P (rates 0 0) 0 := fun h =>
    h.onlyA le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
  have h3 : ∀ {G : FCirc Out}, G.Reaches P (rates 0 0) 0 →
      (G.retry FCirc.onlyY).Reaches P (rates 0 0) 0 := fun h =>
    h.onlyY le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
  exact (h3 (h3 (h2 (h2 (h2 h1))))).mono fun k => by cases k <;> exact le_rfl

omit [Fintype Out] in
/-- **The outcome distribution without faults.** -/
theorem Reaches.bornLaw_toU (hF : F.WF) (h : F.Reaches P (fun _ => 0) 0) :
    (F.toU hF).bornLaw = P := by
  classical
  obtain ⟨-, 𝔅, hT, hδ⟩ := h
  have h1 : 𝔅 ∅ := by
    by_contra hn
    have h2 := hδ (fun B => if B = ∅ then 1 else 0) ⟨fun B => by positivity, by simp, fun S => ?_⟩
    · rw [sum_filter, sum_eq_single_of_mem ∅ (mem_univ _) fun B _ hB => by simp [hB]] at h2
      norm_num [hn] at h2
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · simp
      · refine (sum_eq_zero fun B hB => ite_eq_right fun hB' => ?_).trans_le
          (prod_nonneg fun _ _ => le_rfl)
        exact hS.ne_empty (subset_empty.mp (hB' ▸ (mem_filter.mp hB).2))
  funext y
  refine (FCirc.bornLaw_toU F hF y).trans
    ((hT ∅ h1 (fun _ => false) F.w0 (fun _ _ => rfl) y).trans ?_)
  rw [sum_norm_inVec_w0_sq, mul_one]

/-! ### The sizes -/

omit [Fintype Out] [DecidableEq Out] in
theorem size_front_le (F : FCirc Out) (G : F.S → FCirc (Bool × Bool)) (o : ∀ s, (G s).Q) {c : ℕ}
    (hc : ∀ s, (G s).size ≤ c) : (F.front G o).size ≤ (c + 1) * F.size := by
  have h1 : (F.front G o).size = Fintype.card (F.L ⊕ F.FR G) + Fintype.card (F.FQ G) +
      Fintype.card (F.FY G ⊕ F.FA G) := rfl
  have h2 : ∑ s, (G s).size = ∑ s, Fintype.card (G s).L + ∑ s, Fintype.card (G s).Q +
      (∑ s, Fintype.card (G s).Y + ∑ s, Fintype.card (G s).A) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [size, Fintype.card_sum]
  have h3 : ∑ s, (G s).size ≤ Fintype.card F.S * c :=
    (sum_le_card_nsmul _ _ c fun s _ => hc s).trans_eq (by rw [smul_eq_mul, card_univ])
  have h4 : Fintype.card F.S * c ≤ c * F.size := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left c (Nat.le_add_left _ _)
  rw [h1]
  simp only [Fintype.card_sum, Fintype.card_sigma]
  rw [Nat.add_mul, one_mul, size] at *
  omega

/-- The factor of the size of a round with repeated attempts. -/
noncomputable def retryFactor (M : Bool → Option ℕ) : ℕ :=
  (maker M false).1.size + (maker M true).1.size + 1

omit [Fintype Out] [DecidableEq Out] in
/-- **A round with repeated attempts multiplies the size by at most a constant.** -/
theorem size_retry_le (M : Bool → Option ℕ) (F : FCirc Out) :
    (F.retry M).size ≤ retryFactor M * F.size :=
  size_front_le F _ _ fun s => by
    generalize F.kind s = k
    cases k <;> omega

/-- **The five rounds with repeated attempts multiply the size by at most a constant.** -/
theorem exists_size_purified_le :
    ∃ c : ℕ, ∀ {Out : Type} (F : FCirc Out), F.purified.size ≤ c * F.size := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ {Out : Type} (F : FCirc Out), (F.retry onlyA).size ≤ a * F.size :=
    ⟨_, fun F => size_retry_le onlyA F⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ {Out : Type} (F : FCirc Out), (F.retry onlyY).size ≤ b * F.size :=
    ⟨_, fun F => size_retry_le onlyY F⟩
  refine ⟨b * (b * (a * (a * a))), fun F => ?_⟩
  refine ((hb _).trans (Nat.mul_le_mul_left b ((hb _).trans (Nat.mul_le_mul_left b ((ha _).trans
    (Nat.mul_le_mul_left a ((ha _).trans (Nat.mul_le_mul_left a (ha F))))))))).trans_eq ?_
  simp only [mul_assoc]

omit [Fintype Out] [DecidableEq Out] in
/-- Circuits in front of the slots add locations and qubits. -/
theorem card_le_card_front (F : FCirc Out) (G : F.S → FCirc (Bool × Bool)) (o : ∀ s, (G s).Q) :
    Fintype.card F.L + Fintype.card F.Q ≤
      Fintype.card (F.front G o).L + Fintype.card (F.front G o).Q :=
  Nat.add_le_add (Fintype.card_le_of_injective (Sum.inl : F.L → F.L ⊕ F.FR G) Sum.inl_injective)
    (Fintype.card_le_of_injective (Sum.inl : F.Q → F.FQ G) Sum.inl_injective)

omit [Fintype Out] [DecidableEq Out] in
theorem card_le_card_rounds : ∀ (r : ℕ) (F : FCirc Out), Fintype.card F.L + Fintype.card F.Q ≤
    Fintype.card (rounds r F).L + Fintype.card (rounds r F).Q
  | 0, _ => le_rfl
  | r + 1, F => (Nat.add_le_add
      (Fintype.card_le_of_injective (Sum.inl : F.L → F.DL) Sum.inl_injective)
      (Fintype.card_le_of_injective (Sum.inl : F.Q → F.DQ) Sum.inl_injective)).trans
        (card_le_card_rounds r F.distill)

omit [Fintype Out] [DecidableEq Out] in
theorem card_le_card_purified (F : FCirc Out) : Fintype.card F.L + Fintype.card F.Q ≤
    Fintype.card F.purified.L + Fintype.card F.purified.Q :=
  (card_le_card_front _ _ _).trans ((card_le_card_front _ _ _).trans
    ((card_le_card_front _ _ _).trans ((card_le_card_front _ _ _).trans
      (card_le_card_front _ _ _))))

omit [Fintype Out] [DecidableEq Out] in
theorem size_le (F : FCirc Out) : F.size ≤ 2 * (Fintype.card F.L + Fintype.card F.Q) := by
  have h : Fintype.card F.S ≤ Fintype.card F.Q := Fintype.card_le_of_injective _ F.sq_inj
  rw [size]
  omega

end FCirc

end BS5Fac

namespace BS5Inj

variable {Out : Type} {A : UCirc Out}

theorem card_R_jlevel_le (M : MagicU A) : ∀ n, #(jlevel M n).R ≤ #M.R
  | 0 => le_rfl
  | n + 1 => card_image_le.trans (card_R_jlevel_le M n)

/-- **The size of the tower with injection**: a level multiplies the number of locations by at most
`2955`. -/
theorem card_jlevel_le (M : MagicU A) : ∀ n, Fintype.card (jlevel M n).lv.B.L + #M.R ≤
    2955 ^ n * (Fintype.card A.C.L + #M.R)
  | 0 => (one_mul _).ge
  | n + 1 => by
    have h1 := card_jlevel_le M n
    have h2 := card_R_jlevel_le M n
    have h5 : Fintype.card ({q // q ∈ (jlevel M n).R} × EL) = #(jlevel M n).R * 50 := by
      rw [Fintype.card_prod, Fintype.card_coe, card_EL]
    have h3 : Fintype.card (jlevel M (n + 1)).lv.B.L = #(jlevel M n).R * 50 +
        Fintype.card (BS5Tower.ft false ((jlevel M n).lv.slice 0)).L :=
      Fintype.card_sum.trans (congrArg (· + _) h5)
    have h4 : Fintype.card (BS5Tower.ft false ((jlevel M n).lv.slice 0)).L ≤
        2905 * Fintype.card (jlevel M n).lv.B.L :=
      BS5Tower.card_ft_le false ((jlevel M n).lv.slice 0)
    rw [pow_succ', mul_assoc]
    omega

end BS5Inj
