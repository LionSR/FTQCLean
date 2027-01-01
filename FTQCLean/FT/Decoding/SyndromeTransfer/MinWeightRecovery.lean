/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterChannels
import FTQCLean.FT.Decoding.SyndromeTransfer.PauliPairs

/-!
# Minimum-weight recovery on bounded-degree stabilizer codes

Use the graph in which the support of each measured check is a clique. On every isolated
union of active components, replacing the correction by either of the two errors preserves
the syndrome. Hence both errors are at least as heavy there as the chosen correction.
If the *sum* of their weights is less than the code distance on every component, both
corrected errors act trivially on the encoded input. This is why one gets the whole
distance in the exponent of the amplitude estimate.
-/

open Finset SimpleGraph Matrix ClusterBound ClusterChannels LocationChannels
open ClusterDecoding

namespace SyndromeTransfer

variable {V κ : Type} [Fintype V] [DecidableEq V] {M : κ → Pauli V}
  {C : (κ → F2) → Symp V F2} {s : κ → F2} {Q K : Finset V} {e f : Symp V F2}
  {S : StabCode V} {d : ℕ}

/-- Two distinct qubits are adjacent if they occur together in a check. -/
def coCheck (M : κ → Pauli V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ k, u ∈ Symp.support (M k).toSymp ∧ v ∈ Symp.support (M k).toSymp
  symm := ⟨fun _ _ ⟨hne, k, hu, hv⟩ => ⟨hne.symm, k, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [Fintype κ] : DecidableRel (coCheck M).Adj := fun u v => by
  unfold coCheck
  dsimp
  infer_instance

/-- A check of weight at most `w` contributes at most `w - 1` neighbors of a qubit.
No geometric growth assumption is needed. -/
theorem degree_coCheck_le [Fintype κ] {w b : ℕ}
    (hw : ∀ k, Symp.weight (M k).toSymp ≤ w)
    (hb : ∀ v, #{k | v ∈ Symp.support (M k).toSymp} ≤ b) (v : V) :
    #((coCheck M).neighborFinset v) ≤ b * (w - 1) := by
  let T := univ.filter fun k => v ∈ Symp.support (M k).toSymp
  have hs : (coCheck M).neighborFinset v ⊆
      T.biUnion fun k => (Symp.support (M k).toSymp).erase v := by
    intro u hu
    obtain ⟨hne, k, hv, hu⟩ := ((coCheck M).mem_neighborFinset v u).1 hu
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hv⟩, mem_erase.2 ⟨hne.symm, hu⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _k ∈ T, (w - 1) := by
      refine sum_le_sum fun k hk => ?_
      rw [card_erase_of_mem (mem_filter.1 hk).2]
      exact Nat.sub_le_sub_right (hw k) _
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hb v)

/-- The difference of any two equal-syndrome Pauli labels has zero syndrome
separately on each union of components of a common support bound. -/
theorem syn_restrict_add_eq_zero (hs : syn M e = syn M f)
    (he : Symp.support e ⊆ Q) (hf : Symp.support f ⊆ Q)
    (hK : (coCheck M).IsComponentUnion Q K) : syn M (restrict K (e + f)) = 0 := by
  funext k
  refine form_restrict_of_separation ?_ fun i hi hig j hj hjv => ?_
  · have h2 : ∀ a : F2, a + a = 0 := by decide
    rw [map_add, show Symp.form (M k).toSymp e = Symp.form (M k).toSymp f from
      congrFun hs k, h2]
  · by_cases hij : i = j
    · exact hij ▸ hi
    exact hK.2 hi ((union_subset he hf) (Symp.support_add_subset _ _ hjv)) ⟨hij, k, hig, hj⟩

/-- A minimum-weight representative is locally minimal on any union of components in
a set containing it and an alternative representative of the same syndrome. -/
theorem local_minimum (hC : IsMinWeight M C) (hs : syn M e = s)
    (he : Symp.support e ⊆ Q) (hc : Symp.support (C s) ⊆ Q)
    (hK : (coCheck M).IsComponentUnion Q K) :
    syn M (restrict K (e + C s)) = 0 ∧ #(K ∩ Symp.support (C s)) ≤ #(K ∩ Symp.support e) := by
  have hs' : syn M (C s) = s := by subst s; exact hC.syn_eq e
  have hz := syn_restrict_add_eq_zero (hs.trans hs'.symm) he hc hK
  refine ⟨hz, ?_⟩
  rw [inter_comm K, inter_comm K]
  refine card_inter_le_of_replacement ?_
  have hsyn : syn M (C s + restrict K (e + C s)) = s := by
    funext k
    rw [syn, map_add, show Symp.form (M k).toSymp (restrict K (e + C s)) = 0 from
      congrFun hz k, add_zero]
    exact congrFun hs' k
  simpa only [hsyn] using hC.weight_le (C s + restrict K (e + C s))

omit [Fintype V] in
/-- Components partition the active set, including active qubits on which the net Pauli
happens to cancel. -/
theorem isDecomp_componentsIn (G : SimpleGraph V) (Q : Finset V) :
    IsDecomp (fun _ _ => True) Q (G.componentsIn Q) where
  nonempty _ hk := (mem_componentsIn.1 hk).1.nonempty
  mem_iff v := by
    have eq := congrArg (fun A : Finset V => v ∈ A) (G.biUnion_componentsIn Q)
    simpa only [mem_biUnion, id_eq, eq_iff_iff] using eq.symm
  disj _ hk _ hl hne := G.pairwiseDisjoint_componentsIn Q hk hl hne
  far _ _ _ _ _ := trivial

/-- **Two witnesses suffice.** Both errors must induce the same syndrome. To certify the
first error, the correction is charged against the second on each component. -/
theorem add_correction_mem_hat (hM : S.IsGeneratedBy M) (hd : S.DistGE d)
    (hC : IsMinWeight M C) (hs : syn M e = s) (hs' : syn M f = s)
    (he : Symp.support e ⊆ Q) (hf : Symp.support f ⊆ Q) (hc : Symp.support (C s) ⊆ Q)
    (hsmall : ∀ K ∈ (coCheck M).componentsIn Q,
      #(K ∩ Symp.support e) + #(K ∩ Symp.support f) < d) :
    e + C s ∈ S.hat := by
  have hsum : ∑ K ∈ (coCheck M).componentsIn Q, restrict K (e + C s) = e + C s :=
    sum_restrict (isDecomp_componentsIn _ _) fun _ hi =>
      Symp.notMem_support.1 fun h => hi (union_subset he hc (Symp.support_add_subset _ _ h))
  rw [← hsum]
  refine Submodule.sum_mem _ fun K hk => ?_
  have hK := (mem_componentsIn.1 hk).2
  refine StabCode.distGE_iff_symp.1 hd _ ?_ ?_
  · rw [hM.hat_eq, Symp.mem_dual_span]
    rintro _ ⟨k, rfl⟩
    exact congrFun (local_minimum hC hs he hc hK).1 k
  · rw [Symp.weight, support_restrict]
    have hsub := inter_subset_inter (Subset.refl K) (Symp.support_add_subset e (C s))
    rw [inter_union_distrib_left] at hsub
    exact lt_of_le_of_lt (((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (local_minimum hC hs' hf hc hK).2 _)) (hsmall K hk)

variable {Loc Lab N : Type} [Fintype Loc] [DecidableEq Loc] [DecidableEq Lab] [Zero Lab]
  {near : V → Finset Loc} {x : (Loc → Lab) → (κ → F2) → N → ℂ} {ψ : N → ℂ}

/-- The reported set is the support of the *whole* Pauli correction. -/
def reported (C : (κ → F2) → Symp V F2) (s : κ → F2) : Finset V := Symp.support (C s)

/-- Every nonzero path at outcome `s` has a net Pauli error of syndrome `s`. Its support
is exposed to the faults, and the corrected response is proportional to the input whenever
the error plus the correction is a stabilizer. -/
def PauliResponse (S : StabCode V) (M : κ → Pauli V) (C : (κ → F2) → Symp V F2)
    (near : V → Finset Loc) (x : (Loc → Lab) → (κ → F2) → N → ℂ) (ψ : N → ℂ) : Prop :=
  ∀ u s, x u s ≠ 0 → ∃ e, syn M e = s ∧
    (∀ v ∈ Symp.support e, (near v ∩ faults u).Nonempty) ∧
    (e + C s ∈ S.hat → ∃ c : ℂ, x u s = c • ψ)

variable {ω : PairPath Loc Lab (κ → F2)}

/-- The cost upper bounds the two actual Pauli weights together. Even if a location acts on
several components, each qubit it touches pays only for its own incidences. -/
theorem pair_support_cost
    (he : ∀ v ∈ Symp.support e, (near v ∩ faults ω.1).Nonempty)
    (hf : ∀ v ∈ Symp.support f, (near v ∩ faults ω.2.1).Nonempty)
    (C : (κ → F2) → Symp V F2) :
    let P := pairs near (reported C)
    Symp.support e ⊆ P.active ω ∧ Symp.support f ⊆ P.active ω ∧
      Symp.support (C ω.2.2) ⊆ P.active ω ∧
      ∀ K, #(K ∩ Symp.support e) + #(K ∩ Symp.support f) ≤ P.cost ω K := by
  intro P
  have hq (v : V) : P.touch v ∩ P.faults ω =
      (near v ∩ faults ω.1).disjSum (near v ∩ faults ω.2.1) := by
    ext (l | l) <;> simp [P, pairs]
  refine ⟨?_, ?_, fun v hv => P.mem_active.2 (Or.inl hv), fun K => ?_⟩
  · intro v hv
    refine P.mem_active.2 (Or.inr ?_)
    rw [hq]
    obtain ⟨l, hl⟩ := he v hv
    exact ⟨_, inl_mem_disjSum.2 hl⟩
  · intro v hv
    refine P.mem_active.2 (Or.inr ?_)
    rw [hq]
    obtain ⟨l, hl⟩ := hf v hv
    exact ⟨_, inr_mem_disjSum.2 hl⟩
  · rw [← filter_mem_eq_inter, ← filter_mem_eq_inter, card_filter, card_filter,
      ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [hq, card_disjSum]
    exact Nat.add_le_add (by split <;> [exact (he v ‹_›).card_pos; omega])
      (by split <;> [exact (hf v ‹_›).card_pos; omega])

theorem PauliResponse.balanced (hx : PauliResponse S M C near x ψ)
    (hC : IsMinWeight M C) : Balanced (coCheck M) near (reported C) x := by
  intro ω hω K hK
  obtain ⟨e, hs, he, _⟩ := hx _ _ hω.1
  obtain ⟨f, hs', hf, _⟩ := hx _ _ hω.2
  obtain ⟨heQ, hfQ, hc, hcost⟩ := pair_support_cost (ω := ω) he hf C
  rw [two_mul]
  exact (Nat.add_le_add (local_minimum hC hs heQ hc hK).2
    (local_minimum hC hs' hfQ hc hK).2).trans (hcost K)

theorem PauliResponse.restores [Fintype Lab] [Fintype κ] [DecidableEq κ]
    (hx : PauliResponse S M C near x ψ) (hM : S.IsGeneratedBy M) (hd : S.DistGE d)
    (hC : IsMinWeight M C) : Restores (coCheck M) near (reported C) x ψ d := by
  intro ω hω hgood
  obtain ⟨e, hs, he, he'⟩ := hx _ _ hω.1
  obtain ⟨f, hs', hf, hf'⟩ := hx _ _ hω.2
  obtain ⟨heQ, hfQ, hc, hcost⟩ := pair_support_cost (ω := ω) he hf C
  let Q := (pairs near (reported C)).active ω
  have hsmall : ∀ K ∈ (coCheck M).componentsIn Q,
      #(K ∩ Symp.support e) + #(K ∩ Symp.support f) < d :=
    fun K hk => lt_of_le_of_lt (hcost K) (lt_of_not_ge fun h =>
      hgood (Paths.mem_bad.2 ⟨K, hk, h⟩))
  obtain ⟨b, hb⟩ := he' (add_correction_mem_hat hM hd hC hs hs' heQ hfQ hc hsmall)
  obtain ⟨c, hc'⟩ := hf' (add_correction_mem_hat hM hd hC hs' hs hfQ heQ hc fun K hk =>
    (Nat.add_comm _ _).trans_lt (hsmall K hk))
  exact ⟨b, c, hb, hc'⟩

variable [Fintype κ] [DecidableEq κ]

/-- A normalized syndrome distribution whose fixed representative has locally stochastic
support. The consistency condition only applies to outcomes of nonzero probability. -/
structure ReadoutLaw (M : κ → Pauli V) (C : (κ → F2) → Symp V F2)
    (μ : (κ → F2) → ℝ) (q : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ μ s
  total : ∑ s, μ s = 1
  consistent : ∀ s, μ s ≠ 0 → syn M (C s) = s
  stochastic : SmallSetFlip.IsLocalStochasticSet μ (reported C) q

variable {J : Type} [Fintype J] [DecidableEq J] [Fintype Lab] [Fintype N]
  {j₀ : J} {A : Loc → J → Lab → ℂ} {Δ D r : ℕ} {η p z : ℝ}

omit [DecidableEq J] in
theorem PauliResponse.readoutLaw_of_support (hx : PauliResponse S M C near x ψ)
    (hC : IsMinWeight M C) (hn : Normalized x A) {q : ℝ}
    (hs : SmallSetFlip.IsLocalStochasticSet (readout x A) (reported C) q) :
    ReadoutLaw M C (readout x A) q where
  nonneg := readout_nonneg _ _
  total := sum_readout hn
  consistent s hs := by
    by_contra hne
    have hv : ∀ u, x u s = 0 := by
      intro u
      by_contra hne'
      obtain ⟨e, rfl, _⟩ := hx u s hne'
      exact hne (hC.syn_eq e)
    exact hs (by simp [readout, out, hv])
  stochastic := hs

omit [DecidableEq J] in
theorem PauliResponse.readoutLaw (hx : PauliResponse S M C near x ψ)
    (hC : IsMinWeight M C) (h : PairBound near (reported C) x A η)
    (hl : Layout (coCheck M) near Δ D r) (hr : Rates Δ (2 * D) r 2 η p z) :
    ReadoutLaw M C (readout x A) (p * z ^ 2) :=
  hx.readoutLaw_of_support hC h.normalized (h.isLocalStochasticSet hl (hx.balanced hC) hr)

section Physical

variable {B : Type} [Fintype B] [DecidableEq B] {φ : (V → F2) × B → ℂ}
  {y : (Loc → Lab) → (κ → F2) → (V → F2) × B → ℂ}

omit [Fintype κ] [DecidableEq κ] in
/-- A path with a definite Pauli has a definite syndrome on any code state with reference. -/
theorem syn_of_vec_ne (hM : S.IsGeneratedBy M)
    (hφ : ∀ a, (fun b => φ (b, a)) ∈ S.codeSpace) {u : V → F2 × F2}
    (hne : vec M C φ u s ≠ 0) : syn M (err u) = s := by
  by_contra hs
  apply hne
  funext ⟨v, a⟩
  have he := Pauli.toMatrix_mulVec_mem_syndromeSpace (M := M) (s := 0)
    (GenPauli.ofSymp (err u)) (ψ := fun b => φ (b, a))
    (by rw [hM.syndromeSpace_zero]; exact hφ a)
  rw [zero_add] at he
  have he' : mat (err u) *ᵥ (fun b => φ (b, a)) ∈ Pauli.syndromeSpace M (syn M (err u)) := he
  rw [ClusterChannels.vec, act_apply, correct, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    projMatrix_mulVec_eq_zero (fun k => S.isHermitian (hM.mem k)) (Ne.symm hs) he', mulVec_zero]
  rfl

omit [Fintype Lab] [Fintype κ] [DecidableEq κ] in
/-- An arbitrary scalar phase per path is allowed. -/
theorem pauliResponse_of_vec (hM : S.IsGeneratedBy M)
    (hφ : ∀ a, (fun b => φ (b, a)) ∈ S.codeSpace)
    (F : (Loc → Lab) → V → F2 × F2)
    (hs : ∀ u, ∀ v ∈ Symp.support (err (F u)), (near v ∩ faults u).Nonempty)
    (hy : ∀ u s, ∃ c : ℂ, y u s = c • vec M C φ (F u) s) :
    PauliResponse S M C near y φ := by
  intro u s hne
  obtain ⟨c, hc⟩ := hy u s
  have hs' := syn_of_vec_ne hM hφ (u := F u) (C := C) (s := s)
    (fun h => hne (by rw [hc, h, smul_zero]))
  refine ⟨_, hs', hs u, fun he => ?_⟩
  rw [← hs'] at he
  obtain ⟨b, hb⟩ := vec_eq_smul_of_mem_hat hM hφ he s
  exact ⟨c * b, by rw [hc, hb, smul_smul]⟩

/-- Born probabilities of an ideal check measurement after the Kraus family `K`.
They do not refer to any decoder. -/
noncomputable def syndromeLaw {I : Type} [Fintype I] (M : κ → Pauli V)
    (K : I → Matrix (V → F2) (V → F2) ℂ) (φ : (V → F2) × B → ℂ) (s : κ → F2) : ℝ :=
  ∑ j, let v := act ((Pauli.syndromeSpace M s).projMatrix * K j) φ
       (star v ⬝ᵥ v).re

omit [DecidableEq Lab] [Zero Lab] [DecidableEq J] [Fintype κ] [DecidableEq κ] in
/-- Ideal Pauli correction leaves every syndrome probability unchanged. -/
theorem readout_eq_syndromeLaw {K : (Loc → J) → Matrix (V → F2) (V → F2) ℂ}
    (ho : ∀ j : Loc → J, ∀ s, out y (fun l => A l (j l)) s = act (correct M C s * K j) φ) :
    readout y A = syndromeLaw M K φ := by
  funext s
  unfold readout syndromeLaw
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [ho, correct, Matrix.mul_assoc, star_act_dotProduct, star_act_dotProduct,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat (C s))ᴴ,
    mat_conjTranspose_mul, Matrix.one_mul]

end Physical

omit [DecidableEq J] in
/-- Normalization and a bound on the weight outside the identity column suffice for
the local amplitude condition, with a dimension factor on the nonidentity columns. -/
theorem small_of_normalized_columns {a : J → Lab → ℂ}
    (hn : ∑ y, amplitude a y ^ 2 = 1) (hη : 0 ≤ η)
    (he : ((Fintype.card Lab - 1 : ℕ) : ℝ) * (1 - amplitude a 0 ^ 2) ≤ η ^ 2) :
    Small a η := by
  have herr : ∑ y ∈ univ.erase 0, amplitude a y ^ 2 = 1 - amplitude a 0 ^ 2 :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ _)).trans hn)
  constructor
  · have hn' := sum_nonneg (s := univ.erase (0 : Lab)) (f := fun y => amplitude a y ^ 2)
      (fun y _ => sq_nonneg _)
    nlinarith
  · have hs := sq_sum_le_card_mul_sum_sq (s := univ.erase 0) (f := amplitude a)
    rw [herr, card_erase_of_mem (mem_univ _), card_univ] at hs
    exact le_of_sq_le_sq (hs.trans he) hη

/-- The squared Pauli coefficients of an arbitrary single-qubit operator add up to its
squared Hilbert–Schmidt norm divided by two. -/
theorem sum_sq_coef (K : Matrix F2 F2 ℂ) :
    ∑ q, ‖coef K q‖ ^ 2 = ((Kᴴ * K).trace / 2).re := by
  have h : ∑ q, star (coef K q) * coef K q = (Kᴴ * K).trace / 2 := by
    calc
      _ = ((op (coef K))ᴴ * K).trace / 2 := by
        simp only [op, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, smul_mul,
          trace_sum, trace_smul, smul_eq_mul, sum_div, coef, mul_div_assoc]
      _ = _ := by rw [op_coef]
  rw [← h, Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Complex.sq_norm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The entanglement infidelity of a single-qubit channel at the maximally mixed input,
in the Kraus trace formula. -/
noncomputable def infidelity (K : J → Matrix F2 F2 ℂ) : ℝ :=
  1 - ∑ j, ‖(K j).trace / 2‖ ^ 2

omit [DecidableEq J] in
theorem small_of_infidelity {K : J → Matrix F2 F2 ℂ}
    (hK : IsKrausFamily K) (hη : 0 ≤ η) (he : 3 * infidelity K ≤ η ^ 2) :
    Small (fun j => coef (K j)) η := by
  have ha (q) : amplitude (fun j => coef (K j)) q ^ 2 = ∑ j, ‖coef (K j) q‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  refine small_of_normalized_columns ?_ hη ?_
  · simp only [ha]
    rw [sum_comm]
    simp_rw [sum_sq_coef]
    rw [← Complex.re_sum, ← sum_div, ← trace_sum, hK]
    norm_num [trace_one, F2]
  · have hp : xzMat (0 : F2 × F2).1 (0 : F2 × F2).2 = 1 := by
      ext t s
      simp [xzMat, Matrix.one_apply]
    have hn : Fintype.card (F2 × F2) - 1 = 3 := by decide
    rw [hn, ha]
    simpa only [infidelity, coef, hp, conjTranspose_one, Matrix.one_mul, Nat.cast_ofNat] using he

section Independent

variable {B : Type} [Fintype B] [DecidableEq B] {φ : (V → F2) × B → ℂ}
  {K : V → J → Matrix F2 F2 ℂ}

/-- The product Kraus family for arbitrary independent single-qubit channels. -/
noncomputable def productKraus (K : V → J → Matrix F2 F2 ℂ) (j : V → J) :
    Matrix (V → F2) (V → F2) ℂ := piKron fun v => K v (j v)

/-- Replacing a subset of independent channels by deterministic Paulis
preserves normalization of the measurement and correction instrument. -/
theorem independent_hybrid (j₀ : J) (C : (κ → F2) → Symp V F2) (hM : S.IsGeneratedBy M)
    (hφ1 : star φ ⬝ᵥ φ = 1) (hK : ∀ v, IsKrausFamily (K v)) :
    Hybrid j₀ (ClusterChannels.vec M C φ) (fun v j => coef (K v j)) := by
  intro T y
  refine normalized_vec (fun k => S.isHermitian (hM.mem k))
    (fun i j => S.commute (hM.mem i) (hM.mem j)) C hφ1 fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, ite_true]
    exact isKrausFamily_pauliFamily _ _
  · simp only [hi, ite_false, op_coef]
    exact hK i

omit [DecidableEq J] in
/-- **Independent-channel recovery.** Ideal syndrome readout after arbitrary independent
one-qubit channels admits a locally stochastic Pauli representative at rate `p z²`.
The corrected state, including an arbitrary finite reference, obeys the distance bound
with exponent `d` in `z`. All checks, including redundant ones, may be measured.
The rate premise only uses check sparsity and a one-qubit Kraus trace bound. -/
theorem independent_recovery [Nonempty J] (hM : S.IsGeneratedBy M) (hC : IsMinWeight M C)
    (hφ1 : star φ ⬝ᵥ φ = 1) (hφ : ∀ a, (fun b => φ (b, a)) ∈ S.codeSpace)
    {w b : ℕ} (hw : ∀ k, Symp.weight (M k).toSymp ≤ w)
    (hb : ∀ v, #{k | v ∈ Symp.support (M k).toSymp} ≤ b)
    (hK : ∀ v, IsKrausFamily (K v)) (he : ∀ v, 3 * infidelity (K v) ≤ η ^ 2)
    (hr : Rates (b * (w - 1)) 2 1 2 η p z) :
    ReadoutLaw M C (syndromeLaw M (productKraus K) φ) (p * z ^ 2) ∧
    ∀ d, S.DistGE d → traceDistance (vecMulVec φ (star φ)) (corrected M C K φ) ≤
      Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let near : V → Finset V := fun v => {v}
  let A := fun v j => coef (K v j)
  have hA : ∀ v, Small (A v) η := fun v => small_of_infidelity (hK v) hr.ha (he v)
  have hl : Layout (coCheck M) near (b * (w - 1)) 1 1 := {
    degree := degree_coCheck_le hw hb
    size v := by simp [near]
    spread l := by
      refine (card_le_card (t := {l}) ?_).trans (by simp)
      exact fun i hi => mem_singleton.2 (mem_singleton.1 (mem_filter.1 hi).2).symm }
  have hx : PauliResponse S M C near (ClusterChannels.vec M C φ) φ := by
    refine pauliResponse_of_vec hM hφ id ?_ fun _ _ => ⟨1, (one_smul _ _).symm⟩
    intro u v hv
    have hs := support_err_subset (ω := u) (Φ := faults u)
      fun i hi => by simpa [faults] using hi
    exact ⟨v, mem_inter.2 ⟨mem_singleton_self _, hs hv⟩⟩
  have hh : Hybrid j₀ (ClusterChannels.vec M C φ) A :=
    independent_hybrid j₀ C hM hφ1 hK
  have ho (j : V → J) (s) : out (ClusterChannels.vec M C φ) (fun v => A v (j v)) s =
      act (correct M C s * productKraus K j) φ := by
    simp only [A, out_vec, op_coef, productKraus]
  constructor
  · rw [← readout_eq_syndromeLaw ho]
    exact hx.readoutLaw hC (hh.pairBound hA _ _) hl hr
  · intro d hd
    have hstate : corrected M C K φ = outState (ClusterChannels.vec M C φ) A := by
      simp only [corrected, outState, ho, productKraus]
    rw [hstate]
    exact (hh.pairBound hA _ _).traceDistance_le hl (hx.balanced hC) hr hφ1
      (hx.restores hM hd hC)

end Independent

end SyndromeTransfer
