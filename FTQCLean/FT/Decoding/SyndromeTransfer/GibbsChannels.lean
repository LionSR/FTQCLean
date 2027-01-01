/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer.GibbsTransfer
import FTQCLean.FT.Decoding.SyndromeTransfer.MixedRecovery
import FTQCLean.FT.Decoding.SyndromeTransfer.PropagatedNoise

/-!
# A stochastic model of syndromes from ordered local channels

On the graph of locations, freeze the support of every marked Kraus component.
Propose a random feasible support for the remaining faults subject to the
syndrome. A mark uses the total infidelity budget. Only an unmarked physical
fault omitted by the proposal pays the degree penalty. Project the resulting
location law onto qubits by `SmallSetFlip.IsLocalStochasticSet.spread`.
-/

open Finset SimpleGraph Matrix ClusterChannels IndependentNoise LocationChannels
open scoped ComplexOrder MatrixOrder Kronecker

namespace SyndromeTransfer.LocalChannel

variable {V κ J B : Type} [Fintype V] [DecidableEq V] {M : κ → Pauli V}
  {n Δ D r : ℕ} {T : Fin n → Finset V}

local instance : Zero (Option (Pauli V)) := ⟨none⟩

/-- Two different locations share an edge when some measured check meets
both footprints. Only such locations can compensate each other's syndrome. -/
def checkGraph (M : κ → Pauli V) (T : Fin n → Finset V) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ k, ¬Disjoint (M k).support (T i) ∧ ¬Disjoint (M k).support (T j)
  symm := by
    constructor
    rintro i j ⟨hne, k, hi, hj⟩
    exact ⟨hne.symm, k, hj, hi⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [Fintype κ] : DecidableRel (checkGraph M T).Adj := fun i j => by
  unfold checkGraph
  dsimp
  infer_instance

/-- A closed neighborhood of locations lies over the closed neighborhoods
of the individual sites of one footprint. -/
theorem degree_checkGraph [Fintype κ] (hΔ : ∀ v, #((coCheck M).neighborFinset v) ≤ Δ)
    (hD : 1 ≤ D) (hr : 1 ≤ r) (ht : ∀ l, #(T l) ≤ r) (hi : ∀ v, #(near T v) ≤ D)
    (l : Fin n) : #((checkGraph M T).neighborFinset l) + 1 ≤ r * (Δ + 1) * D := by
  let G := checkGraph M T
  let Q := fun v => insert v ((coCheck M).neighborFinset v)
  have hc (v) : #(Q v) ≤ Δ + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right (hΔ v) _)
  have hn : G.neighborFinset l ⊆ ((T l).biUnion Q).biUnion (near T) := by
    intro i hi'
    obtain ⟨-, k, hl, hi''⟩ := (G.mem_neighborFinset l i).mp hi'
    obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp hl
    obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.mp hi''
    refine mem_biUnion.mpr ⟨u, mem_biUnion.mpr ⟨v, hv', ?_⟩, mem_filter.mpr ⟨mem_univ _, hu'⟩⟩
    by_cases he : u = v
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (((coCheck M).mem_neighborFinset v u).mpr
        ⟨Ne.symm he, k, hv, hu⟩))
  rcases (T l).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he] at hn
    change #(G.neighborFinset l) + 1 ≤ _
    rw [hn.neighborFinset_eq_empty, card_empty]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs : insert l (G.neighborFinset l) ⊆ ((T l).biUnion Q).biUnion (near T) :=
    insert_subset (mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨v, hv, mem_insert_self _ _⟩,
      mem_filter.mpr ⟨mem_univ _, hv⟩⟩) hn
  have hq : #((T l).biUnion Q) ≤ r * (Δ + 1) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun u _ => hc u).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (ht l)
  change #(G.neighborFinset l) + 1 ≤ _
  rw [← card_insert_of_notMem (G.notMem_neighborFinset_self l)]
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  refine (sum_le_sum fun u _ => hi u).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hq

/-- Syndrome of a label path, including all cancellations. -/
def pathSyn (M : κ → Pauli V) (T : Fin n → Finset V) (u : Fin n → Option (Pauli V)) :=
  syn M (history T u).toSymp

theorem pathSyn_apply (M : κ → Pauli V) (T : Fin n → Finset V) (u : Fin n → Option (Pauli V))
    (k : κ) :
    pathSyn M T u k = ∑ l, Symp.form (M k).toSymp (localPauli (T l) (u l)).toSymp := by
  induction n with
  | zero => simp [pathSyn, syn, history]
  | succ n ih =>
    have h := ih (fun l => T l.succ) (fun l => u l.succ)
    simp only [pathSyn, syn, history] at *
    rw [List.ofFn_succ, List.prod_cons, GenPauli.toSymp_mul, map_add, Fin.sum_univ_succ, h]

theorem local_pathSyn (M : κ → Pauli V) (T : Fin n → Finset V) :
    Gibbs.Local (checkGraph M T) (pathSyn M T) := by
  intro e u hs K hK
  funext k
  let A := (M k).support
  let f := fun l y => Symp.form (M k).toSymp (localPauli (T l) y).toSymp
  have hzero (l y) (hd : Disjoint A (T l)) : f l y = 0 :=
    Symp.form_eq_zero_of_disjoint (s := (A : Set V)) (t := (T l : Set V))
      (disjoint_coe.mpr hd) (Symp.mem_supported_iff.mpr subset_rfl)
      (Symp.mem_supported_iff.mpr (support_localPauli _ _))
  have heq (l) (hne : f l (e l) ≠ f l (u l)) :
      l ∈ faults e ∪ faults u ∧ ¬Disjoint A (T l) := by
    refine ⟨?_, fun hd => hne ((hzero l _ hd).trans (hzero _ _ hd).symm)⟩
    by_contra h
    simp only [mem_union, faults, mem_filter, mem_univ, true_and, not_or, not_not,
      ne_eq] at h
    exact hne (by rw [h.1, h.2])
  by_cases h : ∃ l ∈ K, f l (e l) ≠ f l (u l)
  · obtain ⟨l, hl, hd⟩ := h
    rw [hs, pathSyn_apply, pathSyn_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ K
    · simp [Gibbs.splice, hi]
    · rw [Gibbs.splice, ite_eq_right hi]
      by_contra hn
      exact hi (hK.2 hl (heq i hn).1 ⟨fun h => hi (h ▸ hl), k, (heq l hd).2, (heq i hn).2⟩)
  · rw [pathSyn_apply, pathSyn_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ K
    · rw [Gibbs.splice, ite_eq_left hi]
      exact (not_ne_iff.mp fun hn => h ⟨i, hi, hn⟩).symm
    · rw [Gibbs.splice, ite_eq_right hi]

variable [Fintype κ] [DecidableEq κ] {q ε α : ℝ} {S : StabCode V}
  {μ : (κ → F2) → ℝ} {W : Type} [Fintype W]

/-- Any measured distribution admitting a marked trajectory description
on locations has a stochastic Pauli model on the sites, under this budget. -/
theorem models_of_trajectories {I : Type} [Fintype I] {Z : W → Finset (Fin n)}
    {A : W → (Fin n → Option (Pauli V)) → I → ℂ}
    (hz : Gibbs.Frozen Z A)
    (hen : Gibbs.Energy (checkGraph M T) (pathSyn M T) Z A α ε)
    (hμ : ∀ s, μ s = ∑ j, Gibbs.mass (A j) (univ.filter fun u => pathSyn M T u = s))
    (htot : ∑ s, μ s = 1)
    (hΔ : ∀ v, #((coCheck M).neighborFinset v) ≤ Δ)
    (hD : 1 ≤ D) (hr : 1 ≤ r) (ht : ∀ l, #(T l) ≤ r) (hi : ∀ v, #(near T v) ≤ D)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hq : 0 < q) (hq' : q ≤ 1)
    (hs : 4 * r * (Δ + 1 : ℝ) * q ^ r ≤ 1)
    (hb : 4 * D * ε ≤ q ^ r) (ha : 32 * r * (Δ + 1 : ℝ) * D ^ 2 * α ≤ q ^ r) :
    Models M μ q := by
  classical
  let g := r * (Δ + 1) * D - 1
  have hg : ∀ l, #((checkGraph M T).neighborFinset l) ≤ g := fun l =>
    Nat.le_sub_one_of_lt (degree_checkGraph hΔ hD hr ht hi l)
  have hge : (g : ℝ) + 1 = r * (Δ + 1 : ℝ) * D := by
    have he : g + 1 = r * (Δ + 1) * D :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
    exact_mod_cast he
  let t := q ^ r / D
  have hD' : 0 < (D : ℝ) := by positivity
  have ht' : 0 < t := by unfold t; positivity
  have hx : 0 < t / 4 := by positivity
  have hl : SmallSetFlip.IsLocalStochasticSet (Gibbs.mixture (pathSyn M T) Z (t / 4) A)
      faults t := by
    refine hz.target (local_pathSyn _ _) hg hen hα hε ht' ?_ ?_ ?_
    · rw [hge]; unfold t; field_simp; linarith
    · unfold t; rw [le_div_iff₀ hD']; linarith
    · rw [hge]; unfold t; rw [le_div_iff₀ hD']; linarith
  have hn := Gibbs.mixture_nonneg (pathSyn M T) Z hx A
  have he (s) := (hμ s).trans (hz.pushforward (pathSyn M T) hx s).symm
  refine Models.of_sample (F := fun u => (history T u).toSymp) hn ?_ ?_ he
  · rw [← sum_fiberwise _ (pathSyn M T)]
    simp only [← he, htot]
  · have hp := hl.spread hn hD ht hi hq.le hq' (le_of_eq (mul_div_cancel₀ _ hD'.ne'))
    intro R
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hn u)).trans (hp R)
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩
    obtain ⟨l, hl'⟩ := history_support T u v ((mem_filter.mp hu).2 hv)
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hl'
    exact mem_biUnion.mpr ⟨l, h₂, (mem_filter.mp h₁).2⟩

section Marks

variable {Y U N : Type} [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype J] [Fintype N]
  {P : Fin n → Bool × J → Y → ℂ}

/-- The marked locations in one Kraus trajectory. -/
def jumps (j : Fin n → Bool × J) : Finset (Fin n) := univ.filter fun l => (j l).1 = false

/-- Restrict a set of locations to the unmarked component of the channel. -/
def quiet (P : Fin n → Bool × J → Y → ℂ) (L : Finset (Fin n))
    (l : Fin n) (j : Bool × J) (y : Y) : ℂ :=
  if l ∈ L ∧ j.1 = false then 0 else P l j y

/-- Separate the Kraus trajectory index before exchanging supports. -/
def trajectory (σ : (Fin n → Y) → U) (X : (Fin n → Y) → U → N → ℂ)
    (P : Fin n → Bool × J → Y → ℂ) (j : Fin n → Bool × J) (u : Fin n → Y) (i : N) : ℂ :=
  Gibbs.coeff σ X P u (j, i)

omit [Fintype J] [Fintype N] [Fintype Y] in
theorem frozen (h : ∀ l j, P l (false, j) 0 = 0)
    (σ : (Fin n → Y) → U) (X : (Fin n → Y) → U → N → ℂ) :
    Gibbs.Frozen jumps (trajectory σ X P) := by
  intro j u hu l hl
  refine mem_filter.mpr ⟨mem_univ _, fun hz => hu ?_⟩
  funext i
  have ht : P l (j l) (u l) = 0 := by
    rw [hz, show j l = (false, (j l).2) by rw [← (mem_filter.mp hl).2], h]
  have he : ∏ v, P v (j v) (u v) = 0 := prod_eq_zero (mem_univ l) ht
  simp only [trajectory, Gibbs.coeff, he, zero_mul, Pi.zero_apply]

omit [Fintype Y] [DecidableEq Y] [Zero Y] in
theorem sum_trajectory (σ : (Fin n → Y) → U) (X : (Fin n → Y) → U → N → ℂ)
    (P : Fin n → Bool × J → Y → ℂ) (D : Finset (Fin n → Y)) (L : Finset (Fin n)) :
    ∑ j with Disjoint (jumps j) L, Gibbs.mass (trajectory σ X P j) D =
      Gibbs.mass (Gibbs.coeff σ X (quiet P L)) D := by
  rw [Gibbs.mass, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Disjoint (jumps j) L
  · have he (l) (y) : quiet P L l (j l) y = P l (j l) y := by
      exact ite_eq_right fun h => disjoint_left.mp hj (mem_filter.mpr ⟨mem_univ _, h.2⟩) h.1
    simp only [hj, ite_true, Gibbs.mass, trajectory, Gibbs.coeff, he]
  · obtain ⟨l, hl, hl'⟩ := not_disjoint_iff.mp hj
    have he (u : Fin n → Y) : ∏ v, quiet P L v (j v) (u v) = 0 :=
      prod_eq_zero (mem_univ l) (ite_eq_left ⟨hl', (mem_filter.mp hl).2⟩)
    simp [hj, Gibbs.coeff, he]

omit [Fintype Y] [DecidableEq Y] [Zero Y] in
theorem total_trajectory (σ : (Fin n → Y) → U) (X : (Fin n → Y) → U → N → ℂ)
    (P : Fin n → Bool × J → Y → ℂ) (D : Finset (Fin n → Y)) :
    ∑ j, Gibbs.mass (trajectory σ X P j) D = Gibbs.mass (Gibbs.coeff σ X P) D := by
  rw [Gibbs.mass, Fintype.sum_prod_type]
  rfl

end Marks

variable [Fintype J] {δ : ℝ} {K : Fin n → Bool × J → QubitOp V}
  {P : Fin n → Bool × J → Option (Pauli V) → ℂ}

/-- After splitting each environment at its principal direction, every marked
trajectory has zero scalar coefficient at a mark. At an unmarked location the
residual operators have their own, potentially much smaller, energy bound. -/
structure MarkedExpansion (T : Fin n → Finset V) (K : Fin n → Bool × J → QubitOp V)
    (α ε : ℝ) (P : Fin n → Bool × J → Option (Pauli V) → ℂ) : Prop where
  exp : Expansion T K (Real.sqrt ε) P
  complete : ∀ l, ∑ j, (K l j)ᴴ * K l j = 1
  jump : ∀ l j, P l (false, j) none = 0
  quietBound : ∀ l, ∑ j, (K l (true, j) - P l (true, j) none • 1)ᴴ *
    (K l (true, j) - P l (true, j) none • 1) ≤ α • (1 : QubitOp V)

open KrausCenter in
/-- The split can be made without changing any channel, increasing any
footprint, or incurring a Kraus-rank or local-dimension penalty. -/
theorem MixedNoise.marked_expansion {L : Fin n → J → QubitOp V}
    (h : MixedNoise T L (fun _ => δ) (fun _ => ε)) (hε : 0 ≤ ε) (hs : ε < 1) :
    ∃ K : Fin n → Bool × J → QubitOp V, ∃ P,
      MarkedExpansion T K (quietEnergy δ ε) ε P ∧
      ∀ l, (KrausFamily.mk (Bool × J) (K l)).map = (KrausFamily.mk J (L l)).map := by
  choose c hc hc' he hα using fun l =>
    exists_principal (h.complete l) (h.dist l) (h.infidelity l) hs
  let H := fun l => principal (L l) (c l)
  let K := fun l => branch (L l) (c l) (H l)
  have hav (l) := average_principal (L l) (c l) (hc l)
  have hH (l) : Matrix.IsSupportedOn (X := fun _ : V => F2) (H l) (T l) := by
    unfold H principal
    rw [← Complex.coe_smul]
    apply IsSupportedOn.smul
    unfold average
    refine sum_induction _ (fun A : QubitOp V => Matrix.IsSupportedOn (X := fun _ : V => F2)
      A (T l)) (fun _ _ ha hb => ha.add hb) (IsSupportedOn.zero _) ?_
    exact fun j _ => (h.support l j).smul _
  have ht (l j) : Matrix.IsSupportedOn (X := fun _ : V => F2) (K l j) (T l) := by
    unfold K branch
    split
    · exact (hH l).smul _
    · exact (h.support l _).sub ((hH l).smul _)
  choose P hp hp' using fun l j => exists_coefficients (ht l j) (branchCenter (c l) j)
  refine ⟨K, P, ⟨⟨fun l j => ?_, fun l => ?_, fun l => ?_⟩,
    fun l => (complete_branch (hav l)).trans (h.complete l),
    fun l j => hp l (false, j), fun l => ?_⟩, fun l => map_branch (hav l)⟩
  · rw [op, Fintype.sum_option, hp', hp, localPauli, map_one]
    abel
  · simp only [hp, branchCenter_sq, hc']
  · simp only [hp, Real.sq_sqrt hε]
    exact (residual_branch (hav l)).le.trans (he l)
  · simp only [hp]
    exact hα l

/-- Ordered multiplication charges every constrained location once. The set
`L` is the part of the physical support missed by the proposed synthetic path. -/
theorem MarkedExpansion.quiet_mask_le (h : MarkedExpansion T K α ε P)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) {U F L : Finset (Fin n)} (hF : F ⊆ U) (hL : L ⊆ F) :
    let O := fun l j => op (T l) (mask (quiet P L) U F l j)
    ∑ j, (ordered O j)ᴴ * ordered O j ≤ (α ^ #L * ε ^ #(F \ L)) • (1 : QubitOp V) := by
  intro O
  let b := fun l => (if l ∈ L then α else 1) * (if l ∈ F \ L then ε else 1)
  have hb : ∏ l, b l = α ^ #L * ε ^ #(F \ L) := by
    simp only [b, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
  rw [← hb]
  refine ordered_le O b (fun _ => mul_nonneg (ite_nonneg hα zero_le_one)
    (ite_nonneg hε zero_le_one)) fun l => ?_
  by_cases hl : l ∈ L
  · have ht (j : J) : O l (true, j) = K l (true, j) - P l (true, j) none • 1 := by
      have he : mask (quiet P L) U F l (true, j) = mask P U F l (true, j) := by
        funext y
        simp [mask, quiet]
      unfold O
      rw [he, h.exp.op_mask, ite_eq_left (hF (hL hl)), ite_eq_left (hL hl)]
    have hf (j : J) : O l (false, j) = 0 := by simp [O, op, mask, quiet, hl]
    simpa only [Fintype.sum_prod_type, Fintype.sum_bool, hf, ht, conjTranspose_zero, zero_mul,
      sum_const_zero, add_zero, b, hl, mem_sdiff, not_true_eq_false, and_false, ite_true,
      ite_false, mul_one] using h.quietBound l
  · have he (j) : O l j = op (T l) (mask P U F l j) := by
      apply congrArg (op (T l))
      funext y
      simp [mask, quiet, hl]
    simpa only [he, b, hl, mem_sdiff, not_false_eq_true, and_true, ite_false, one_mul,
      Real.sq_sqrt hε] using h.exp.local_mask_le h.complete U F hF l

variable [Fintype B] [DecidableEq B] {ψ : (V → F2) × B → ℂ}

omit [Fintype κ] [DecidableEq κ] in
/-- On a code input, the measured response is supported on the syndrome of the
entire ordered history. -/
theorem pathSyn_of_ne (hM : S.IsGeneratedBy M)
    (hφ : ∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace) (u : Fin n → Option (Pauli V))
    (s : κ → F2) (hne : response M 0 ψ T u s ≠ 0) : pathSyn M T u = s := by
  by_contra hs
  apply hne
  funext ⟨v, a⟩
  have he := Pauli.toMatrix_mulVec_mem_syndromeSpace (M := M) (s := 0)
    (history T u) (ψ := fun b => ψ (b, a)) (by rw [hM.syndromeSpace_zero]; exact hφ a)
  rw [zero_add] at he
  change Pauli.toMatrix (history T u) *ᵥ (fun b => ψ (b, a)) ∈
    Pauli.syndromeSpace M (pathSyn M T u) at he
  rw [response, act_apply, correct, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    projMatrix_mulVec_eq_zero (fun k => S.isHermitian (hM.mem k)) (Ne.symm hs) he, mulVec_zero]
  rfl

/-- Summation over all trajectories avoiding marks on `L` is the energy
of a single constrained instrument. No estimate sums the absolute Pauli
coefficients of a location. -/
theorem MarkedExpansion.energy (h : MarkedExpansion T K α ε P)
    (hM : S.IsGeneratedBy M) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hφ : ∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace) (hα : 0 ≤ α) (hε : 0 ≤ ε) :
    Gibbs.Energy (checkGraph M T) (pathSyn M T) jumps
      (trajectory (pathSyn M T) (response M 0 ψ T) P) α ε := by
  intro U F L hF hL
  rw [sum_comm]
  simp only [sum_trajectory, Gibbs.mass_cell _ (pathSyn_of_ne hM hφ) _ hF]
  refine energy_le_of_sum_le (C := 0) hM hψ ?_
    (h.quiet_mask_le hα hε (U := U ∪ (checkGraph M T).outerBoundary U)
      (hF.trans subset_union_left) hL)
  intro j s
  exact out_response _ _ _ _ _ _

omit [DecidableEq κ] in
/-- The full ordered syndrome law is the mixture used by the support exchange. -/
theorem MarkedExpansion.readout (h : MarkedExpansion T K α ε P)
    (hM : S.IsGeneratedBy M) (hφ : ∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace) (s : κ → F2) :
    syndromeLaw M (ordered K) ψ s =
      ∑ j, Gibbs.mass (trajectory (pathSyn M T) (response M 0 ψ T) P j)
        (univ.filter fun u => pathSyn M T u = s) := by
  have ho : ∀ j : Fin n → Bool × J, ∀ s, out (response M 0 ψ T) (fun l => P l (j l)) s =
      act (correct M 0 s * ordered K j) ψ := by
    intro j s
    simp only [out_response, h.exp.full, ordered]
  rw [← readout_eq_syndromeLaw ho, total_trajectory, Gibbs.mass_readout (pathSyn_of_ne hM hφ)]
  rfl

/-- The map of an ordered Kraus product depends only on the map at each location. -/
theorem map_chain (L : Fin n → J → QubitOp V) :
    (chain L).map = (List.ofFn fun l => (KrausFamily.mk J (L l)).map).prod := by
  let O : Fin n → J → Module.End ℂ (QubitOp V) := fun l j => sandwich (L l j) (L l j)
  have he (u : Fin n → J) : ordered O u = sandwich (ordered L u) (ordered L u) :=
    ChannelMasks.ordered_sandwich L u u
  have h := ordered_sum O (fun _ _ => 1)
  simp only [one_smul, prod_const_one, he] at h
  simp only [map_eq_sum_sandwich]
  exact h.symm

omit [Fintype κ] [DecidableEq κ] in
/-- Born probabilities for a syndrome instrument depend only on the map,
even for inputs entangled with a reference. -/
theorem syndromeLaw_trace (M : κ → Pauli V) (L : J → QubitOp V)
    (ψ : (V → F2) × B → ℂ) (s : κ → F2) :
    syndromeLaw M L ψ s =
      (blockExt ((KrausFamily.single (Pauli.syndromeSpace M s).projMatrix).map ∘ₗ
        (KrausFamily.mk J L).map) B (vecMulVec ψ (star ψ))).trace.re := by
  let H := (Pauli.syndromeSpace M s).projMatrix
  have he : (KrausFamily.single H).map ∘ₗ (KrausFamily.mk J L).map =
      ((KrausFamily.single H).comp (KrausFamily.mk J L)).map :=
    LinearMap.ext fun x => (KrausFamily.map_comp (KrausFamily.single H) (KrausFamily.mk J L) x).symm
  rw [he, blockExt_kraus]
  change _ = (∑ p : Unit × J, ((H * L p.2) ⊗ₖ (1 : Matrix B B ℂ)) *
    vecMulVec ψ (star ψ) * ((H * L p.2) ⊗ₖ (1 : Matrix B B ℂ))ᴴ).trace.re
  rw [Fintype.sum_prod_type, Fintype.sum_unique, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, dotProduct_comm]
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem syndromeLaw_congr {L : Fin n → J → QubitOp V} {A : Fin n → W → QubitOp V}
    (h : ∀ l, (KrausFamily.mk J (L l)).map = (KrausFamily.mk W (A l)).map) :
    syndromeLaw M (ordered L) ψ = syndromeLaw M (ordered A) ψ := by
  have he : (chain L).map = (chain A).map := by simp only [map_chain, h]
  funext s
  unfold chain at he
  rw [syndromeLaw_trace, syndromeLaw_trace M (ordered A), he]

omit [DecidableEq κ] in
/-- **Exact syndrome simulation for ordered local noise.** For locations
of arity at most `r` and incidence at most `D`, the target site rate needs
to cover `4 D ε` and `32 r (Δ+1) D² quietEnergy δ ε` after taking the `r`th
power. Only the principal residual pays a degree penalty. There is no
geometric hypothesis or reordering of intersecting locations.

This is equality in law on the measured checks, sufficient for any decoder
statistic depending on that input. It does not equate recovered channels. -/
theorem MixedNoise.models {L : Fin n → J → QubitOp V}
    (h : MixedNoise T L (fun _ => δ) (fun _ => ε))
    (hM : S.IsGeneratedBy M) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hφ : ∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace)
    (hΔ : ∀ v, #((coCheck M).neighborFinset v) ≤ Δ)
    (hD : 1 ≤ D) (hr : 1 ≤ r) (ht : ∀ l, #(T l) ≤ r) (hi : ∀ v, #(near T v) ≤ D)
    (hε : 0 ≤ ε) (hq : 0 < q) (hq' : q ≤ 1)
    (hs : 4 * r * (Δ + 1 : ℝ) * q ^ r ≤ 1)
    (hb : 4 * D * ε ≤ q ^ r)
    (ha : 32 * r * (Δ + 1 : ℝ) * D ^ 2 * KrausCenter.quietEnergy δ ε ≤ q ^ r) :
    Models M (syndromeLaw M (ordered L) ψ) q := by
  classical
  have hε' : ε < 1 := by
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith [pow_le_one₀ hq.le hq' (n := r), mul_nonneg (sub_nonneg.mpr hd) hε]
  have hα := KrausCenter.quietEnergy_nonneg (δ := δ) hε hε'
  obtain ⟨K, P, hexp, heq⟩ := h.marked_expansion hε hε'
  rw [← syndromeLaw_congr heq]
  refine models_of_trajectories (frozen hexp.jump _ _) (hexp.energy hM hψ hφ hα hε)
    (hexp.readout hM hφ) ?_ hΔ hD hr ht hi hα hε hq hq' hs hb ha
  exact sum_syndromeLaw hM hψ (FT.sum_conjTranspose_mul_prod_ofFn n K hexp.complete)

end SyndromeTransfer.LocalChannel
