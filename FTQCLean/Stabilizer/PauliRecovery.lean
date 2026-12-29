/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.KrausCenter
import FTQCLean.Quantum.Channel.Operations
import FTQCLean.Quantum.Channel.Recovery
import FTQCLean.Stabilizer.ErasureFidelity
import FTQCLean.Stabilizer.MLDecoding

/-!
# Quantum recovery and randomized coset decoding

Fletcher, *Channel-Adapted Quantum Error Correction*, arXiv:0706.3400,
Section 2.7, Theorem 1: for a stabilizer encoding of a maximally mixed
source followed by a known Pauli channel, a maximum-likelihood coset
decoder attains optimal entanglement fidelity.

We compare decoders pointwise on individual Pauli errors. This allows a
single randomized table to compete with a quantum recovery for every
law at once, including in the absence of a specified prior. Likewise,
correct decision branches can be realized by one perfect recovery on
the entire correctable set, with no distributional assumption.
-/

open Finset Matrix

namespace CosetDecoding

variable {V Syn : Type} [AddCommGroup V] [Fintype V] [Fintype Syn] [DecidableEq Syn]
  {T : AddSubgroup V} {σ : V → Syn} {f : V → ℝ}

open Classical in
/-- A distribution on deterministic correction tables that dominates
the score `f` on each error separately. -/
def Dominates (T : AddSubgroup V) (σ : V → Syn) (w : (Syn → V) → ℝ) (f : V → ℝ) : Prop :=
  (∀ Q, 0 ≤ w Q) ∧ (∑ Q, w Q = 1) ∧
  ∀ e, f e ≤ ∑ Q with e - Q (σ e) ∈ T, w Q

omit [AddCommGroup V] in
/-- Independent sampling of the rows of a table realizes the
prescribed single-syndrome marginals. -/
theorem marginal (q : Syn → V → ℝ) (ht : ∀ s, ∑ v, q s v = 1)
    (s : Syn) (v : V) [DecidableEq V] :
    ∑ Q : Syn → V with Q s = v, ∏ t, q t (Q t) = q s v := by
  let g (t : Syn) (x : V) := if t = s ∧ x ≠ v then 0 else q t x
  have he (Q : Syn → V) : (if Q s = v then ∏ t, q t (Q t) else 0) =
      ∏ t, g t (Q t) := by
    by_cases h : Q s = v
    · rw [ite_eq_left h]
      refine prod_congr rfl fun t _ => (ite_eq_right ?_).symm
      rintro ⟨rfl, h'⟩
      exact h' h
    · rw [ite_eq_right h]
      exact (prod_eq_zero (mem_univ s) (by simp [g, h])).symm
  rw [sum_filter]
  simp_rw [he]
  rw [← Fintype.prod_sum, prod_eq_single s]
  · simp [g]
  · intro t _ h
    simp only [g, h, false_and, ite_false, ht]
  · simp

omit [DecidableEq Syn] [Fintype Syn] in
private theorem row_distribution (hcos : ∀ u v, u - v ∈ T → σ u = σ v)
    (hn : ∀ v, 0 ≤ f v)
    (hb : ∀ (I : Type) [Fintype I] (a : I → V), (∀ i j, σ (a i) = σ (a j)) →
      (∀ i j, i ≠ j → a i - a j ∉ T) → ∑ i, f (a i) ≤ 1) :
    ∃ q : Syn → V → ℝ, (∀ s v, 0 ≤ q s v) ∧ (∀ s, ∑ v, q s v = 1) ∧
      ∀ v, ∃ u, v - u ∈ T ∧ f v ≤ q (σ v) u := by
  classical
  let π := QuotientAddGroup.mk' T
  have hπ (u v : V) : π u = π v ↔ u - v ∈ T := by
    rw [eq_comm, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq, neg_add_eq_sub]
  have hrep (x : V ⧸ T) : ∃ u : V, π u = x ∧ ∀ v, π v = x → f v ≤ f u := by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨u, hu, hm⟩ := exists_max_image (univ.filter fun v => π v = x) f
      ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    exact ⟨u, (mem_filter.mp hu).2, fun v hv => hm v (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩
  choose r hr hmax using hrep
  let A (s : Syn) := univ.filter fun u => σ u = s ∧ r (π u) = u
  have hA (s : Syn) : ∑ u ∈ A s, f u ≤ 1 := by
    rw [← sum_coe_sort]
    refine hb _ Subtype.val (fun i j => ?_) (fun i j hne h => ?_)
    · exact (mem_filter.mp i.property).2.1.trans (mem_filter.mp j.property).2.1.symm
    · exact hne (Subtype.ext ((mem_filter.mp i.property).2.2.symm.trans
        ((congrArg r ((hπ _ _).mpr h)).trans (mem_filter.mp j.property).2.2)))
  let q (s : Syn) (v : V) := (if v ∈ A s then f v else 0) +
    if v = 0 then 1 - ∑ u ∈ A s, f u else 0
  have hw (s : Syn) (v : V) : 0 ≤ if v = 0 then 1 - ∑ u ∈ A s, f u else 0 :=
    ite_nonneg (sub_nonneg.mpr (hA s)) le_rfl
  refine ⟨q, fun s v => add_nonneg (ite_nonneg (hn v) le_rfl) (hw s v), fun s => ?_,
    fun v => ⟨r (π v), (hπ _ _).mp (hr _).symm, ?_⟩⟩
  · simp [q, sum_add_distrib]
  · have hr' : r (π v) ∈ A (σ v) := mem_filter.mpr ⟨mem_univ _,
      hcos _ _ ((hπ _ _).mp (hr _)), congrArg r (hr _)⟩
    unfold q
    rw [ite_eq_left hr']
    exact (hmax _ _ rfl).trans (le_add_of_nonneg_right (hw _ _))

/-- A score budget of one on each family of distinct cosets of a
syndrome suffices for simultaneous classical simulation from above. -/
theorem exists_dominating (hcos : ∀ u v, u - v ∈ T → σ u = σ v)
    (hn : ∀ v, 0 ≤ f v)
    (hb : ∀ (I : Type) [Fintype I] (a : I → V), (∀ i j, σ (a i) = σ (a j)) →
      (∀ i j, i ≠ j → a i - a j ∉ T) → ∑ i, f (a i) ≤ 1) :
    ∃ w, Dominates T σ w f := by
  classical
  obtain ⟨q, hq, ht, hr⟩ := row_distribution hcos hn hb
  let w (Q : Syn → V) := ∏ s, q s (Q s)
  have hw (Q) : 0 ≤ w Q := prod_nonneg fun s _ => hq _ _
  refine ⟨w, hw, ?_, fun v => ?_⟩
  · unfold w
    rw [← Fintype.prod_sum]
    simp [ht]
  · obtain ⟨u, hu, hf⟩ := hr v
    rw [← marginal q ht (σ v) u] at hf
    refine hf.trans (sum_le_sum_of_subset_of_nonneg ?_ fun Q _ _ => hw Q)
    intro Q hQ
    exact mem_filter.mpr ⟨mem_univ _, by rwa [(mem_filter.mp hQ).2]⟩

theorem Dominates.bound {w : (Syn → V) → ℝ} (hw : Dominates T σ w f)
    {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∑ v, p v * f v ≤ ∑ Q, w Q * succProb T σ p Q := by
  classical
  refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hw.2.2 v) (hp v)).trans_eq ?_
  simp only [succProb, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun Q _ => sum_congr rfl fun v _ => by rw [mul_comm]

theorem Dominates.le_maxLikelihood {w : (Syn → V) → ℝ} (hw : Dominates T σ w f)
    {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    {N : AddSubgroup V} (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) (hTN : T ≤ N)
    {Q : Syn → V} (hQ : IsMaxLikelihood T σ p Q) :
    ∑ v, p v * f v ≤ succProb T σ p Q := by
  refine (hw.bound hp).trans ?_
  have he := sum_le_sum (s := univ) fun Q' _ => mul_le_mul_of_nonneg_left
    (succProb_le_of_isMaxLikelihood hσ hTN hp hQ Q') (hw.1 Q')
  rwa [← sum_mul, hw.2.1, one_mul] at he

end CosetDecoding

open Pauli Capacity CosetDecoding

open IndependentNoise
open scoped ComplexOrder MatrixOrder

namespace Capacity

variable {k : Type} [Fintype k] [DecidableEq k]

/-- On a channel the maximally entangled test bounds *half* the
diamond distance. -/
theorem one_sub_entFidelity_le_half_diamondNorm [Nonempty k] {K : KrausFamily k k}
    (hK : K.IsTP) :
    1 - entFidelity K.map ≤ diamondNorm (K.map - LinearMap.id) / 2 := by
  let ρ := (Fintype.card k : ℂ)⁻¹ • (1 : Matrix k k ℂ)
  have hm : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : ρ.PosSemidef := PosSemidef.one.smul (by positivity)
  have ht : ρ.trace = 1 := by
    rw [show ρ = _ from rfl, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hm]
  have he : entFidelity K.map = ‖KrausCenter.center K.op ρ‖ ^ 2 := by
    rw [entFidelity_map, EuclideanSpace.norm_sq_eq, sum_div]
    refine sum_congr rfl fun i _ => ?_
    change Complex.normSq (K.op i).trace / (Fintype.card k : ℝ) ^ 2 = ‖(ρ * K.op i).trace‖ ^ 2
    rw [show ρ = _ from rfl, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
      norm_mul, norm_inv, Complex.norm_natCast, Complex.normSq_eq_norm_sq,
      mul_pow, inv_pow, div_eq_inv_mul]
  rw [he]
  exact KrausCenter.one_sub_center_sq_le_diamondNorm hK hp ht

end Capacity

namespace KrausFamily

variable {I n m : Type} [Fintype I] {p : I → ℝ}

/-- A finite mixture of channels with arbitrary, possibly different
Kraus index types. -/
noncomputable def randomize (p : I → ℝ) (K : I → KrausFamily n m) : KrausFamily n m :=
  mixture (fun x : Σ i, (K i).Index => p x.1) (fun x => (K x.1).op x.2)

theorem map_randomize [Fintype n] (hp : ∀ i, 0 ≤ p i) (K : I → KrausFamily n m)
    (ρ : Matrix n n ℂ) :
    (randomize p K).map ρ = ∑ i, (p i : ℂ) • (K i).map ρ := by
  rw [randomize, map_mixture (fun x : Σ i, (K i).Index => hp x.1), Fintype.sum_sigma]
  simp only [map_apply, Finset.smul_sum]

theorem isTP_randomize [Fintype m] [DecidableEq n] (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) {K : I → KrausFamily n m} (hK : ∀ i, (K i).IsTP) :
    (randomize p K).IsTP := by
  refine isTP_mixture_of_sum (fun x : Σ i, (K i).Index => hp x.1) ?_
  rw [Fintype.sum_sigma]
  simp only [← Finset.smul_sum]
  change (∑ i, (p i : ℂ) • (K i).effect) = 1
  simp_rw [fun i => isTP_iff_effect_eq_one.mp (hK i)]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, ht, Complex.ofReal_one, one_smul]

end KrausFamily

namespace IndependentNoise

variable {k I : Type} [Fintype k] [DecidableEq k] [Fintype I]
  {p : I → ℝ}

/-- Convexity of the error relative to the identity. -/
theorem half_diamondNorm_convex (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (Φ : I → Module.End ℂ (Matrix k k ℂ)) :
    diamondNorm ((∑ i, (p i : ℂ) • Φ i) - LinearMap.id) / 2 ≤
      ∑ i, p i * (diamondNorm (Φ i - LinearMap.id) / 2) := by
  have he : (∑ i, (p i : ℂ) • Φ i) - LinearMap.id =
      ∑ i, (p i : ℂ) • (Φ i - LinearMap.id) := by
    simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, ht,
      Complex.ofReal_one, one_smul]
  rw [he]
  refine (div_le_div_of_nonneg_right (diamondNorm_sum_le _ _) zero_le_two).trans_eq ?_
  rw [sum_div]
  exact sum_congr rfl fun i _ => by
    rw [diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i), mul_div_assoc]

end IndependentNoise

namespace StabCode.PauliRecovery

variable {ι k V Syn : Type} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]
  {S : StabCode ι} {D : KrausFamily (ι → F2) k} (U : Encoder S.codeSpace k)

/-- The logical channel for one fixed error. -/
noncomputable def branch (D : KrausFamily (ι → F2) k) (P : Pauli ι) :=
  D.precomp (toMatrix P * U.toMatrix)

/-- Entanglement fidelity for an individual Pauli, with a maximally mixed source. -/
noncomputable def score (D : KrausFamily (ι → F2) k) (P : Pauli ι) : ℝ :=
  entFidelity (branch U D P).map

theorem isTP_branch (hD : D.IsTP) (P : Pauli ι) : (branch U D P).IsTP := by
  apply hD.precomp
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix P)ᴴ,
    conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul, U.isometry]

theorem score_nonneg (D : KrausFamily (ι → F2) k) (P : Pauli ι) : 0 ≤ score U D P :=
  entFidelity_map_nonneg _

variable [Nonempty k]

/-- Any family in one syndrome with pairwise different stabilizer cosets
has total score at most one, regardless of the decoding channel. -/
theorem sum_score_le (hD : D.IsTP) {I : Type} [Fintype I] (P : I → Pauli ι)
    (hs : ∀ i j, (P i)⁻¹ * P j ∈ S.normalizer)
    (hd : ∀ i j, i ≠ j → ((P i)⁻¹ * P j).toSymp ∉ S.hat) :
    ∑ i, score U D (P i) ≤ 1 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    let i₀ := Classical.choice h
    let R i := (P i₀)⁻¹ * P i
    have hr (i) : R i ∈ S.normalizer := hs _ _
    have hn (i j) (hne : i ≠ j) : ((R i)⁻¹ * R j).toSymp ∉ S.hat := by
      simpa [R, mul_assoc] using hd i j hne
    let L i := compressedPauli U (R i)
    let K := branch U D (P i₀)
    have he (i) : (K.precomp (L i)).map = (branch U D (P i)).map := by
      have hh : toMatrix (P i₀) * U.toMatrix * L i = toMatrix (P i) * U.toMatrix := by
        rw [Matrix.mul_assoc, mul_compressedPauli U (hr i), ← Matrix.mul_assoc, ← map_mul]
        simp [R]
      refine LinearMap.ext fun ρ => ?_
      simp only [K, branch, KrausFamily.map_precomp]
      rw [← hh]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    refine le_of_eq_of_le ?_ (sum_entFidelity_precomp_le (K := K) (isTP_branch U hD (P i₀))
      L (compressedPauli_orthogonal U R hr hn))
    exact sum_congr rfl fun i _ => congrArg entFidelity (he i).symm

variable [AddCommGroup V] {P : V → Pauli ι} {T : AddSubgroup V} {σ : V → Syn}

/-- The syndrome and stabilizer classes of a family of Pauli errors.
Both the full Pauli space and phase-only errors admit this description. -/
structure Model (S : StabCode ι) (P : V → Pauli ι) (T : AddSubgroup V)
    (σ : V → Syn) : Prop where
  syndrome : ∀ u v, σ u = σ v ↔ (P v)⁻¹ * P u ∈ S.normalizer
  stabilizer : ∀ u v, u - v ∈ T ↔ ((P v)⁻¹ * P u).toSymp ∈ S.hat

omit [DecidableEq ι] in
theorem Model.of_coset (M : Model S P T σ) (u v : V) (h : u - v ∈ T) : σ u = σ v :=
  (M.syndrome _ _).mpr (mem_normalizer_iff_toSymp.mpr
    (S.hat_le_dual ((M.stabilizer _ _).mp h)))

/-- One distribution on correction tables, chosen without knowing the
noise law, matches or beats a given quantum recovery on every error. -/
theorem Model.dominating [Fintype V] [Fintype Syn] [DecidableEq Syn]
    (M : Model S P T σ) (hD : D.IsTP) :
    ∃ w, Dominates T σ w (fun v => score U D (P v)) := by
  refine exists_dominating M.of_coset (fun v => score_nonneg U _ _) ?_
  intro I _ a ha hd
  exact sum_score_le U hD (fun i => P (a i)) (fun i j => (M.syndrome _ _).mp (ha j i))
    (fun i j hij he => hd j i hij.symm ((M.stabilizer _ _).mpr he))

/-- Any deterministic correction table has a quantum realization that
is exactly the identity on every successful branch. The table need
not correct all syndromes consistently. -/
theorem Model.realize (M : Model S P T σ) (Q : Syn → V) :
    ∃ D : KrausFamily (ι → F2) k, D.IsTP ∧
      ∀ v, v - Q (σ v) ∈ T → (branch U D (P v)).map = LinearMap.id := by
  let E := P '' {v | v - Q (σ v) ∈ T}
  have hc : S.CorrectsPaulis E := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hn
    have hs := (M.syndrome v u).mpr hn
    change u - Q (σ u) ∈ T at hu
    change v - Q (σ v) ∈ T at hv
    rw [hs] at hv
    exact (M.stabilizer _ _).mp (by simpa using T.sub_mem hv hu)
  obtain ⟨D, hd⟩ := U.isQECC_iff.mpr (corrects_codeSpace_iff.mpr hc)
  refine ⟨D, hd.isTP, fun v hv => LinearMap.ext fun ρ => ?_⟩
  have ht : (KrausFamily.single (toMatrix (P v))).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
      conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
  have he := hd.map_map_eq U.isometry ht
    (fun _ => Submodule.subset_span ⟨P v, ⟨v, hv, rfl⟩, rfl⟩) ρ
  simpa only [branch, KrausFamily.map_precomp, KrausFamily.map_single,
    LinearMap.id_apply, conjTranspose_mul, Matrix.mul_assoc] using he

open Classical in
/-- A randomized table admits a single quantum implementation.
Its half diamond distance to identity, on every error separately,
is at most the probability of an incorrect decision. -/
theorem Model.randomized [Fintype Syn] [DecidableEq Syn] (M : Model S P T σ)
    [Fintype V] {w : (Syn → V) → ℝ} (hw : ∀ Q, 0 ≤ w Q) (ht : ∑ Q, w Q = 1) :
    ∃ D : KrausFamily (ι → F2) k, D.IsTP ∧
      ∀ v, diamondNorm ((branch U D (P v)).map - LinearMap.id) / 2 ≤
        1 - ∑ Q, if v - Q (σ v) ∈ T then w Q else 0 := by
  classical
  choose D hd he using M.realize U
  refine ⟨KrausFamily.randomize w D, KrausFamily.isTP_randomize hw ht hd, fun v => ?_⟩
  let Φ Q := (branch U (D Q) (P v)).map
  have hr : (branch U (KrausFamily.randomize w D) (P v)).map = ∑ Q, (w Q : ℂ) • Φ Q := by
    refine LinearMap.ext fun ρ => ?_
    simp only [branch, KrausFamily.map_precomp, KrausFamily.map_randomize hw, Φ,
      LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hr]
  refine (half_diamondNorm_convex hw ht Φ).trans ?_
  conv_rhs => rw [← ht, ← sum_sub_distrib]
  refine sum_le_sum fun Q _ => ?_
  by_cases h : v - Q (σ v) ∈ T
  · have hh : Φ Q = LinearMap.id := he Q v h
    simp [h, hh, diamondNorm_zero]
  · rw [ite_eq_right h, sub_zero]
    refine mul_le_of_le_one_right (hw _) ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_)
    refine (diamondNorm_sub_le _ _).trans ?_
    have h1 : diamondNorm (Φ Q) ≤ 1 := diamondNorm_map_le_one (isTP_branch U (hd Q) _)
    have h2 := diamondNorm_id_le (k := k)
    linarith

variable [Fintype V] {p : V → ℝ}

/-- The entire channel, including encoding, Pauli mixture and decoding. -/
noncomputable def channel (P : V → Pauli ι) (p : V → ℝ) (D : KrausFamily (ι → F2) k) :=
  (D.comp (KrausFamily.mixture p (fun v => toMatrix (P v)))).precomp U.toMatrix

omit [Nonempty k] [AddCommGroup V] in
theorem isTP_channel (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1) (hD : D.IsTP) :
    (channel U P p D).IsTP := by
  refine (hD.comp (KrausFamily.isTP_mixture hp ht ?_)).precomp U.isometry
  intro i
  rw [conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]

omit [Nonempty k] [AddCommGroup V] in
theorem map_channel (hp : ∀ v, 0 ≤ p v) (D : KrausFamily (ι → F2) k) :
    (channel U P p D).map = ∑ v, (p v : ℂ) • (branch U D (P v)).map := by
  refine LinearMap.ext fun ρ => ?_
  simp only [channel, branch, KrausFamily.map_precomp, KrausFamily.map_comp,
    KrausFamily.map_mixture hp, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    conjTranspose_mul, Matrix.mul_assoc]

omit [Nonempty k] [AddCommGroup V] in
theorem fidelity (hp : ∀ v, 0 ≤ p v) (D : KrausFamily (ι → F2) k) :
    entFidelity (channel U P p D).map = ∑ v, p v * score U D (P v) := by
  rw [map_channel U hp, entFidelity_sum_smul]
  rfl

variable [Fintype Syn] [DecidableEq Syn]

/-- One implementation of a randomized table works simultaneously
for every Pauli law. -/
theorem Model.implement (M : Model S P T σ) {w : (Syn → V) → ℝ}
    (hw : ∀ Q, 0 ≤ w Q) (ht : ∑ Q, w Q = 1) :
    ∃ D : KrausFamily (ι → F2) k, D.IsTP ∧ ∀ p : V → ℝ, (∀ v, 0 ≤ p v) → (∑ v, p v = 1) →
      diamondNorm ((channel U P p D).map - LinearMap.id) / 2 ≤
        1 - ∑ Q, w Q * succProb T σ p Q := by
  classical
  obtain ⟨D, hD, he⟩ := M.randomized U hw ht
  refine ⟨D, hD, fun p hp hp' => ?_⟩
  rw [map_channel U hp]
  refine (half_diamondNorm_convex hp hp' _).trans
    ((sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (he v) (hp v)).trans_eq ?_)
  simp only [mul_sub, mul_one, sum_sub_distrib, hp', succProb, mul_sum, mul_ite, mul_zero]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun Q _ => sum_congr rfl fun v _ => by rw [mul_comm]

/-- **Distribution-free equivalence.** Fix any collection of Pauli
laws, with a possibly different target on each law. One quantum
recovery attains all the targets for entanglement infidelity if and
only if one distribution on syndrome tables does so for failure
probability. The same equivalence holds with half diamond distance.
More generally, any loss between those two metrics has this property. -/
theorem Model.robust_iff (M : Model S P T σ) (A : Set (V → ℝ))
    (hA : ∀ q ∈ A, (∀ v, 0 ≤ q v) ∧ ∑ v, q v = 1)
    (ε : (V → ℝ) → ℝ) (loss : KrausFamily k k → ℝ)
    (hl : ∀ K : KrausFamily k k, K.IsTP → 1 - entFidelity K.map ≤ loss K)
    (hu : ∀ K : KrausFamily k k, K.IsTP →
      loss K ≤ diamondNorm (K.map - LinearMap.id) / 2) :
    (∃ D : KrausFamily (ι → F2) k, D.IsTP ∧ ∀ p ∈ A, loss (channel U P p D) ≤ ε p) ↔
      ∃ w : (Syn → V) → ℝ, (∀ Q, 0 ≤ w Q) ∧ (∑ Q, w Q = 1) ∧
        ∀ p ∈ A, 1 - ∑ Q, w Q * succProb T σ p Q ≤ ε p := by
  constructor
  · rintro ⟨D, hD, hd⟩
    obtain ⟨w, hw⟩ := M.dominating U hD
    refine ⟨w, hw.1, hw.2.1, fun p hp => ?_⟩
    obtain ⟨hn, ht⟩ := hA p hp
    have he := (hl _ (isTP_channel U (P := P) hn ht hD)).trans (hd p hp)
    rw [fidelity U hn] at he
    exact (sub_le_sub_left (hw.bound hn) _).trans he
  · rintro ⟨w, hw, ht, he⟩
    obtain ⟨D, hD, hd⟩ := M.implement U hw ht
    refine ⟨D, hD, fun p hp => ?_⟩
    obtain ⟨hn, ht'⟩ := hA p hp
    exact (hu _ (isTP_channel U hn ht' hD)).trans ((hd p hn ht').trans (he p hp))

omit [DecidableEq Syn] [Fintype Syn] in
/-- **Optimal recovery for a fixed Pauli law.** The maximum-likelihood
success probability is the optimum entanglement fidelity (Fletcher,
arXiv:0706.3400, Theorem 1). Its complement is the minimum half diamond
distance. Both optima are attained by a single decoder. -/
theorem Model.optimal [Finite Syn] (M : Model S P T σ) {N : AddSubgroup V}
    (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    {Q : Syn → V} (hQ : IsMaxLikelihood T σ p Q) :
    (∀ D : KrausFamily (ι → F2) k, D.IsTP →
      entFidelity (channel U P p D).map ≤ succProb T σ p Q ∧
        1 - succProb T σ p Q ≤ diamondNorm ((channel U P p D).map - LinearMap.id) / 2) ∧
    ∃ D : KrausFamily (ι → F2) k, D.IsTP ∧
      entFidelity (channel U P p D).map = succProb T σ p Q ∧
      diamondNorm ((channel U P p D).map - LinearMap.id) / 2 = 1 - succProb T σ p Q := by
  classical
  let _ := Fintype.ofFinite Syn
  have hTN : T ≤ N := fun v hv => by
    have hh := (hσ v 0).mp (M.of_coset v 0 (by simpa using hv))
    simpa using hh
  have he (D : KrausFamily (ι → F2) k) (hD : D.IsTP) :
      entFidelity (channel U P p D).map ≤ succProb T σ p Q := by
    obtain ⟨_, hw⟩ := M.dominating U hD
    rw [fidelity U hp]
    exact hw.le_maxLikelihood hp hσ hTN hQ
  have hf (D : KrausFamily (ι → F2) k) (hD : D.IsTP) :=
    one_sub_entFidelity_le_half_diamondNorm (isTP_channel U (P := P) hp ht hD)
  refine ⟨fun D hD => ⟨he D hD, (sub_le_sub_left (he D hD) _).trans (hf D hD)⟩, ?_⟩
  let w (R : Syn → V) : ℝ := if R = Q then 1 else 0
  obtain ⟨D, hD, hd⟩ := M.implement U (w := w) (fun R => ite_nonneg zero_le_one le_rfl)
    (by simp [w])
  have hb := hd p hp ht
  simp only [w, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at hb
  have hc := he D hD
  have hh := hf D hD
  exact ⟨D, hD, by linarith, by linarith⟩

omit [DecidableEq ι] in
/-- All Pauli errors, with syndromes from any generating family. -/
theorem full {X : Type} {A : X → Pauli ι} (hA : S.IsGeneratedBy A) :
    Model S (fun e : Symp ι F2 => GenPauli.ofSymp e) S.hat.toAddSubgroup (sympSyndrome A) := by
  constructor
  · intro u v
    rw [hA.sympSyndrome_eq_iff, mem_normalizer_iff_toSymp, GenPauli.toSymp_mul,
      GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
      neg_add_eq_sub, Submodule.mem_toAddSubgroup]
  · intro u v
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp, neg_add_eq_sub, Submodule.mem_toAddSubgroup]

omit [DecidableEq ι] in
theorem phase_syndrome {X : Type} {C : CSSCode ι} {A : Matrix X ι F2}
    (hA : LinearCode.ofGenerator A = C.C_X) (u v : ι → F2) :
    A *ᵥ u = A *ᵥ v ↔ u - v ∈ C.C_X.dual.toAddSubgroup := by
  rw [Submodule.mem_toAddSubgroup, ← hA, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck, mulVec_sub, sub_eq_zero]

omit [DecidableEq ι] in
/-- Phase errors on an arbitrary CSS code, including redundant checks. -/
theorem phase {X : Type} {C : CSSCode ι} {A : Matrix X ι F2}
    (hA : LinearCode.ofGenerator A = C.C_X) :
    Model C.toStabCode Pauli.ofZ C.C_Z.toAddSubgroup (fun e => A *ᵥ e) := by
  constructor
  · intro u v
    rw [phase_syndrome hA, GenPauli.ofZ_inv, ← GenPauli.ofZ_add, neg_add_eq_sub,
      CSSCode.ofZ_mem_normalizer_toStabCode_iff, Submodule.mem_toAddSubgroup]
  · intro u v
    rw [GenPauli.ofZ_inv, ← GenPauli.ofZ_add, neg_add_eq_sub,
      CSSCode.mem_hat_toStabCode, GenPauli.toSymp_ofZ, Symp.x_mk, Symp.z_mk,
      Submodule.mem_toAddSubgroup, and_iff_right (zero_mem _)]

end StabCode.PauliRecovery
