/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.PowerLawThreshold
import FTQCLean.FT.PeriodHamiltonian

/-!
# Noise periods with interactions of several locations

In a period the Hamiltonian is `1 ⊗ HB t + ∑ a, H a t`, where the term `H a t` acts on the qubits of
all locations in the set `supp a`, for example of two distant locations, and on the environment.

* `norm_sum_cover_limitW_le`: the terms that touch a set `Q` of locations. If every term touches at
  most `m` locations, and the norms of the terms that touch any one location have a sum of at most
  `ρ ^ m`, the sum over all sets of terms that touch every location in `Q` has norm at most
  `ρ ^ #Q`. In the library this is `PowerLawThreshold.isLocallyBounded_coverWeight` for a finite
  time step; here it is proved for the limit of continuous time, with a different bound for every
  term.
* `amplitudes_pairs`: the case of pairs of locations.
* `amplitudes_events`: **the evolution is a sum over fault paths with locally bounded amplitudes**,
  with the rate `ρ`.

The source of the bound is D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231. For pairs
of locations, `m = 2`, the rate is the square root of the total strength at a location.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies PeriodAmplitudes NonMarkovianModel
  NonMarkovianLimit PeriodHamiltonian FaultPathExpansion PowerLawThreshold
open scoped Kronecker Matrix.Norms.L2Operator

namespace PeriodEvents

/-! ### Terms that touch several locations -/

section Cover

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {r : ℕ} {HS HB : ℝ → A}
  {h : Fin (r + 1) → ℝ → A} {Ev S : Type} [Fintype Ev] [DecidableEq Ev] [Finite S] [DecidableEq S]

omit [Nontrivial A] in
/-- One fine step of a self-adjoint term is close to the identity. -/
theorem norm_stepExp_sub_one_le' {k : A} (hk : IsSelfAdjoint k) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖stepExp k Δ - 1‖ ≤ Δ * ‖k‖ := by
  have hc : (-(Δ : ℂ) * Complex.I) • k = Complex.I • ((-Δ : ℝ) • k) := by
    rw [show (-(Δ : ℂ) * Complex.I) = Complex.I * ((-Δ : ℝ) : ℂ) by push_cast; ring, mul_smul,
      Complex.coe_smul]
  unfold stepExp
  rw [hc]
  refine (NonMarkovianOverhead.norm_exp_I_smul_sub_one_le
    ((IsSelfAdjoint.all (-Δ)).smul hk)).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hΔ]

/-- The bound for a fine time step. -/
theorem norm_sum_cover_fineW_le (e : Ev ≃ Fin (r + 1)) (supp : Ev → Finset S)
    (hsS : ∀ t, IsSelfAdjoint (HS t)) (hsB : ∀ t, IsSelfAdjoint (HB t))
    (hsh : ∀ a t, IsSelfAdjoint (h a t)) {g : Ev → ℝ}
    (hg : ∀ a, ∀ t ∈ Set.Icc (0 : ℝ) ((1 : ℕ) : ℝ), ‖h (e a) t‖ ≤ g a) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, #(supp a) ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsum : ∀ l, ∑ a with l ∈ supp a, g a ≤ ρ ^ m) (Q : Finset S) {K : ℕ} (hK : 1 ≤ K) :
    ‖∑ F with Q ⊆ F.biUnion supp, fineW HS HB h (fun _ a => e.symm a) 1 K F‖ ≤ ρ ^ #Q := by
  classical
  have := Fintype.ofFinite S
  set M := fineEvolution (r := r) HS HB 1 K
  set loc := fineLoc (r := r) (fun _ a => e.symm a) 1 K with hloc
  set X := fun k : Fin (1 * K * (r + 1)) => fineX h 1 K k
  have hM : ∀ y, ‖M y‖ ≤ ∏ k, ‖y k‖ :=
    norm_interleavedProduct_le fun k => norm_fineG_le HS HB hsS hsB k
  have hX : ∀ k, ‖X k‖ ≤ 1 := fun k => norm_stepExp_le_one (hsh _ _) _
  have hg0 : ∀ a, 0 ≤ g a := fun a => (norm_nonneg _).trans (hg a 0 ⟨le_rfl, by simp⟩)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hstep : ∀ k, ‖X k - 1‖ ≤ 1 / K * g (loc k) := by
    intro k
    have h1 : e (loc k) = slot r k := by rw [hloc]; simp [fineLoc]
    refine (norm_stepExp_sub_one_le' (hsh _ _) ?_).trans ?_
    · rw [fineΔ_eq le_rfl]; positivity
    · rw [fineΔ_eq le_rfl]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← h1]
      exact hg _ _ (ftime_mem le_rfl hK k)
  have hblock : ∀ a, ∑ k with loc k = a, ‖X k - 1‖ ≤ g a := by
    intro a
    have h1 : #(univ.filter fun k => loc k = a) ≤ K := by
      have h2 := card_block_fineLoc_le (r := r) (fun _ a => e.symm a) (D := 1) (K := K)
        (by omega) a
      have h3 : locCount (r := r) (fun _ a => e.symm a) 1 a = 1 := by
        unfold locCount
        rw [card_eq_one]
        refine ⟨(0, e a), ext fun ⟨j, b⟩ => ?_⟩
        simp only [mem_filter, mem_product, mem_range, mem_univ, and_true, mem_singleton,
          Prod.mk.injEq, Nat.lt_one_iff, Equiv.symm_apply_eq]
      rw [h3, mul_one] at h2
      exact h2
    calc _ ≤ ∑ _k ∈ univ.filter fun k => loc k = a, 1 / (K : ℝ) * g a :=
          sum_le_sum fun k hk => (mem_filter.1 hk).2 ▸ hstep k
      _ = #(univ.filter fun k => loc k = a) * (1 / (K : ℝ) * g a) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (1 / (K : ℝ) * g a) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast h1) ?_
          exact mul_nonneg (by positivity) (hg0 a)
      _ = g a := by field_simp
  have hR : ∀ l, ∑ k with l ∈ supp (loc k), ‖X k - 1‖ ≤ ρ ^ m := by
    intro l
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun a _ => hblock a).trans (hsum l))
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun k => l ∈ supp (loc k))
      (t := univ.filter fun a => l ∈ supp a) (g := loc) fun k hk => by simpa using hk]
    refine sum_congr rfl fun a ha => sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨h1 ▸ (mem_filter.1 ha).2, h1⟩⟩
  have hcov := isLocallyBounded_coverWeight M hM (fun k => supp (loc k)) X hX hm0
    (fun k => hm _) (by positivity) hR hρ0 hρ1 le_rfl Q
  rw [prod_const] at hcov
  refine le_trans (le_of_eq (congrArg _ ?_)) hcov
  -- both sums are sums over the sets of fine steps
  have h1 : ∑ F with Q ⊆ F.biUnion supp, fineW HS HB h (fun _ a => e.symm a) 1 K F =
      ∑ G : Finset (Fin (1 * K * (r + 1))) with Q ⊆ (G.image loc).biUnion supp,
        M (G.piecewise (fun k => X k - 1) 1) := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun G : Finset (Fin (1 * K * (r + 1))) =>
      Q ⊆ (G.image loc).biUnion supp) (t := univ.filter fun F : Finset Ev => Q ⊆ F.biUnion supp)
      (g := fun G => G.image loc) fun G hG => by simpa using hG]
    refine sum_congr rfl fun F hF => ?_
    unfold fineW fineWeight
    refine sum_congr ?_ fun _ _ => rfl
    ext G
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h1 => ⟨h1 ▸ (mem_filter.1 hF).2, h1⟩, fun h1 => h1.2⟩
  have h2 : ∑ Ω with Q ⊆ Ω, coverWeight M (fun k => supp (loc k)) X Ω =
      ∑ G : Finset (Fin (1 * K * (r + 1))) with Q ⊆ eventFaultPath (fun k => supp (loc k)) G,
        M (G.piecewise (fun k => X k - 1) 1) := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun G : Finset (Fin (1 * K * (r + 1))) =>
      Q ⊆ eventFaultPath (fun k => supp (loc k)) G) (t := univ.filter fun Ω : Finset S => Q ⊆ Ω)
      (g := eventFaultPath fun k => supp (loc k)) fun G hG => by simpa using hG]
    refine sum_congr rfl fun Ω hΩ => ?_
    unfold coverWeight
    refine sum_congr ?_ fun _ _ => rfl
    ext G
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h1 => ⟨h1 ▸ (mem_filter.1 hΩ).2, h1⟩, fun h1 => h1.2⟩
  rw [h1, h2]
  refine sum_congr ?_ fun _ _ => rfl
  ext G
  have h3 : (G.image loc).biUnion supp = eventFaultPath (fun k => supp (loc k)) G := by
    rw [image_biUnion]; rfl
  rw [mem_filter, mem_filter, h3]

/-- **The terms that touch all locations in `Q`**, in the limit of continuous time. -/
theorem norm_sum_cover_limitW_le (e : Ev ≃ Fin (r + 1)) (supp : Ev → Finset S)
    (hsS : ∀ t, IsSelfAdjoint (HS t)) (hsB : ∀ t, IsSelfAdjoint (HB t))
    (hsh : ∀ a t, IsSelfAdjoint (h a t)) (hcS : Continuous HS) (hcB : Continuous HB)
    (hch : ∀ a, Continuous (h a)) {g : Ev → ℝ}
    (hg : ∀ a, ∀ t ∈ Set.Icc (0 : ℝ) ((1 : ℕ) : ℝ), ‖h (e a) t‖ ≤ g a) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, #(supp a) ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsum : ∀ l, ∑ a with l ∈ supp a, g a ≤ ρ ^ m) (Q : Finset S) :
    ‖∑ F with Q ⊆ F.biUnion supp, limitW HS HB h (fun _ a => e.symm a) 1 F‖ ≤ ρ ^ #Q := by
  have hlim : Filter.Tendsto (fun K : ℕ => ‖∑ F with Q ⊆ F.biUnion supp,
      fineW HS HB h (fun _ a => e.symm a) 1 K F‖) Filter.atTop
        (nhds ‖∑ F with Q ⊆ F.biUnion supp, limitW HS HB h (fun _ a => e.symm a) 1 F‖) :=
    (tendsto_finsetSum _ fun F _ => tendsto_fineW le_rfl hcS.continuousOn hcB.continuousOn
      (fun a => (hch a).continuousOn) F).norm
  refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun K hK => ?_⟩)
  exact norm_sum_cover_fineW_le e supp hsS hsB hsh hg hm0 hm hρ0 hρ1 hsum Q hK

end Cover

/-! ### The amplitudes of a period -/

variable {S X ι E Ev : Type} [DecidableEq S] [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Fintype Ev]
  {P : S → X → Pauli ι} {q : S → Prop} [DecidablePred q] {ls : List S}

/-- The Hamiltonian of a period with the terms `H a`. -/
noncomputable def eventHamiltonian (ι : Type) [Fintype ι] [DecidableEq ι] (HB : ℝ → Matrix E E ℂ)
    (H : Ev → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) (t : ℝ) :
    Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ :=
  (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB t + ∑ a, H a t

/-- **The conditions for a period with interactions of several locations.** The term `H a t` is a
sum of Pauli errors at the locations in `supp a` times operators on the environment, and has norm at
most `g a`. The terms that touch any one location have a total strength of at most `ρ ^ m`. -/
structure IsEventPeriod (f : (S → X → ℂ) → Matrix (ι → F2) (ι → F2) ℂ) (A : Finset S)
    (HB : ℝ → Matrix E E ℂ) (H : Ev → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ)
    (supp : Ev → Finset S) (g : Ev → ℝ) (m : ℕ) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  le_one : ρ ≤ 1
  pos : 0 < m
  isHermitian_bath : ∀ t, (HB t).IsHermitian
  continuous_bath : Continuous HB
  isHermitian_term : ∀ a t, (H a t).IsHermitian
  continuous_term : ∀ a, Continuous (H a)
  mem_term : ∀ a t, H a t ∈ faultSpan E f (supp a)
  supp_subset : ∀ a, supp a ⊆ A
  card_supp : ∀ a, #(supp a) ≤ m
  norm_term_le : ∀ a, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H a t‖ ≤ g a
  sum_le : ∀ l, ∑ a with l ∈ supp a, g a ≤ ρ ^ m

omit [DecidableEq S] [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] in
theorem faultSpan_mono {f : (S → X → ℂ) → Matrix (ι → F2) (ι → F2) ℂ} {Φ Φ' : Finset S}
    (h : Φ ⊆ Φ') : faultSpan E f Φ ≤ faultSpan E f Φ' :=
  Submodule.span_mono fun _ ⟨ω, B, hω, e⟩ => ⟨ω, B, fun s hs => hω s fun h' => hs (h h'), e⟩

variable [Nonempty E] [Nonempty Ev]

/-- **The evolution of a period with interactions of several locations is a sum over fault paths
with locally bounded amplitudes.** -/
theorem amplitudes_events [Finite S] (hP : IsLabelling P) (hl : ls.Nodup)
    {HB : ℝ → Matrix E E ℂ} {H : Ev → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    {supp : Ev → Finset S} {g : Ev → ℝ} {m : ℕ} {ρ : ℝ}
    (hH : IsEventPeriod (listOp P q ls) (ls.toFinset.filter q) HB H supp g m ρ) :
    ∃ K : Finset S → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      Amplitudes (R := Unit) (ls.toFinset.filter q) ρ (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (eventHamiltonian ι HB H) 1) fun _ => listOp P q ls := by
  classical
  have := Fintype.ofFinite S
  set A := ls.toFinset.filter q with hA
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card Ev = r + 1 :=
    ⟨Fintype.card Ev - 1, by have := Fintype.card_pos (α := Ev); omega⟩
  let e : Ev ≃ Fin (r + 1) := (Fintype.equivFin Ev).trans (finCongr hr)
  let HS' : ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun _ => 0
  let HB' : ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun t =>
    (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB t
  let h' : Fin (r + 1) → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun a => H (e.symm a)
  let cloc : ℕ → Fin (r + 1) → Ev := fun _ a => e.symm a
  have hcS : Continuous HS' := continuous_const
  have hcB : Continuous HB' := continuous_kronecker 1 hH.continuous_bath
  have hch : ∀ a, Continuous (h' a) := fun a => hH.continuous_term _
  have hsS : ∀ t, IsSelfAdjoint (HS' t) := fun _ => IsSelfAdjoint.zero _
  have hsB : ∀ t, IsSelfAdjoint (HB' t) := fun t => by
    change (_ ⊗ₖ _)ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, (hH.isHermitian_bath t).eq]
  have hsh : ∀ a t, IsSelfAdjoint (h' a t) := fun a t => hH.isHermitian_term _ t
  let W := limitW HS' HB' h' cloc 1
  have hbound : ∀ Q : Finset S, ‖∑ F with Q ⊆ F.biUnion supp, W F‖ ≤ ρ ^ #Q :=
    norm_sum_cover_limitW_le e supp hsS hsB hsh hcS hcB hch (g := g) (fun a t ht => by
      have h1 : h' (e a) = H a := congrArg H (e.symm_apply_apply a)
      rw [h1]
      exact hH.norm_term_le a t (by simpa using ht))
      hH.pos hH.card_supp hH.nonneg hH.le_one hH.sum_le
  have hsumh : ∀ (Ξ : Finset Ev) t, ∑ a, (if e.symm a ∈ Ξ then h' a t else 0) =
      ∑ a ∈ Ξ, H a t := by
    intro Ξ t
    rw [e.symm.sum_comp fun a => if a ∈ Ξ then H a t else 0, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext a; simp
  have htotal : ∑ F, W F = timeOrderedExp (eventHamiltonian ι HB H) 1 := by
    have h1 := sum_limitW (cloc := cloc) le_rfl hcS.continuousOn hcB.continuousOn
      fun a => (hch a).continuousOn
    rw [Nat.cast_one] at h1
    refine h1.trans (congrArg (fun H => timeOrderedExp H 1) (funext fun t => ?_))
    have h2 := hsumh univ t
    simp only [mem_univ, ite_true] at h2
    rw [h2]
    change 0 + HB' t + _ = _
    rw [zero_add]; rfl
  have hswitch : ∀ (Ξ : Finset Ev) (Φ : Finset S), Ξ.biUnion supp ⊆ Φ →
      switchedEvolution HS' HB' h' cloc 1 Ξ ∈ spanAlgebra E hP q ls Φ := by
    intro Ξ Φ hΞ
    have h3 : (fun t => ∑ i, blockTerms HS' HB' h' cloc Ξ 0 i t) = fun t =>
        HB' (((0 : ℕ) : ℝ) + t) + ∑ a ∈ Ξ, H a (((0 : ℕ) : ℝ) + t) := by
      funext t
      unfold blockTerms
      rw [sum_fullTerms, hsumh]
      change 0 + _ + _ = _
      rw [zero_add]
    unfold switchedEvolution
    refine tprod_mem 1 fun k hk => ?_
    obtain rfl : k = 0 := by omega
    rw [h3]
    have hadd : Continuous fun t : ℝ => ((0 : ℕ) : ℝ) + t := continuous_const.add continuous_id
    refine timeOrderedExp_mem (isClosed_spanAlgebra hP Φ) (Continuous.continuousOn ?_) fun t => ?_
    · exact (hcB.comp hadd).add (continuous_finsetSum _ fun a _ =>
        (hH.continuous_term a).comp hadd)
    · refine Subalgebra.add_mem _ (bath_mem hP Φ _) (Subalgebra.sum_mem _ fun a ha => ?_)
      exact faultSpan_mono ((subset_biUnion_of_mem supp ha).trans hΞ) (hH.mem_term a _)
  have hcover : ∀ F : Finset Ev, F.biUnion supp ⊆ A := fun F =>
    biUnion_subset.2 fun a _ => hH.supp_subset a
  have hsumW : ∀ Q ⊆ A, ∑ Φ ∈ A.powerset with Q ⊆ Φ, ∑ F with F.biUnion supp = Φ ∩ A, W F =
      ∑ F with Q ⊆ F.biUnion supp, W F := by
    intro Q hQ
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun F : Finset Ev => Q ⊆ F.biUnion supp)
      (t := A.powerset.filter fun Φ => Q ⊆ Φ) (g := fun F => F.biUnion supp) fun F hF =>
        mem_filter.2 ⟨mem_powerset.2 (hcover F), (mem_filter.1 hF).2⟩]
    refine sum_congr rfl fun Φ hΦ => sum_congr ?_ fun _ _ => rfl
    obtain ⟨h4, h5⟩ := mem_filter.1 hΦ
    ext F
    simp only [mem_filter, mem_univ, true_and]
    rw [inter_eq_left.2 (mem_powerset.1 h4)]
    exact ⟨fun h6 => ⟨h6 ▸ h5, h6⟩, fun h6 => h6.2⟩
  refine ⟨fun Φ => ∑ F with F.biUnion supp = Φ ∩ A, W F, fun _ => ?_, fun Φ => ?_, fun Φ _ => ?_,
    fun Q hQ => ?_, fun _ => ?_, ?_⟩
  · exact (expansion_list (0 : X) (fun s x => Pauli.toMatrix (P s x)) q hl).depends
  · funext _
    simp only [inter_assoc, inter_self]
  · refine Submodule.sum_mem _ fun F hF => ?_
    have h4 := (mem_filter.1 hF).2
    change limitW HS' HB' h' cloc 1 F ∈ spanAlgebra E hP q ls (Φ ∩ A)
    unfold limitW
    refine Subalgebra.sum_mem _ fun Ξ hΞ => Subalgebra.zsmul_mem _ (hswitch Ξ _ ?_) _
    rw [← h4]
    exact biUnion_subset_biUnion_of_subset_left _ (mem_powerset.1 hΞ)
  · rw [funext fun _ : Unit => hsumW Q hQ]
    exact bounded_of_norm_le (hbound Q)
  · have h4 := hsumW ∅ (empty_subset _)
    simp only [empty_subset, filter_true] at h4
    rw [h4, htotal]
  · refine preserves_of_isometry ?_
    refine timeOrderedExp_star_mul (Continuous.continuousOn ?_) fun t => ?_
    · exact hcB.add (continuous_finsetSum _ fun a _ => hH.continuous_term a)
    · exact (hsB t).add (isSelfAdjoint_sum _ fun a _ => hH.isHermitian_term a t)

/-! ### Pairs of locations -/

/-- **The conditions for a period with interactions of pairs of locations.** The term `H s s' t` is
a sum of Pauli errors at `s` and `s'` times operators on the environment, and has norm at most
`g s s'`. The pair `(s, s)` is the term of one location. -/
structure IsPairPeriod (f : (S → X → ℂ) → Matrix (ι → F2) (ι → F2) ℂ) (A : Finset S)
    (HB : ℝ → Matrix E E ℂ) (H : S → S → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ)
    (g : S → S → ℝ) : Prop where
  isHermitian_bath : ∀ t, (HB t).IsHermitian
  continuous_bath : Continuous HB
  isHermitian_term : ∀ s ∈ A, ∀ s' ∈ A, ∀ t, (H s s' t).IsHermitian
  continuous_term : ∀ s ∈ A, ∀ s' ∈ A, Continuous (H s s')
  mem_term : ∀ s ∈ A, ∀ s' ∈ A, ∀ t, H s s' t ∈ faultSpan E f {s, s'}
  norm_term_le : ∀ s ∈ A, ∀ s' ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H s s' t‖ ≤ g s s'

/-- The Hamiltonian `1 ⊗ HB t + ∑ s s', H s s' t` with all pairs of locations in `A`. -/
noncomputable def pairHamiltonian (ι : Type) [Fintype ι] [DecidableEq ι] (A : Finset S)
    (HB : ℝ → Matrix E E ℂ) (H : S → S → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) (t : ℝ) :
    Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ :=
  (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB t + ∑ s ∈ A, ∑ s' ∈ A, H s s' t

omit [Nonempty Ev] [Fintype Ev] in
/-- **A period with interactions of pairs** has locally bounded amplitudes. The rate `ρ` is the
square root of the total strength of the terms at a location. -/
theorem amplitudes_pairs [Finite S] (hP : IsLabelling P) (hl : ls.Nodup)
    (hne : (ls.toFinset.filter q).Nonempty) {HB : ℝ → Matrix E E ℂ}
    {H : S → S → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} {g : S → S → ℝ}
    (hH : IsPairPeriod (listOp P q ls) (ls.toFinset.filter q) HB H g) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hsum : ∀ l, ∑ s ∈ ls.toFinset.filter q, (g l s + g s l) ≤ ρ ^ 2) :
    ∃ K : Finset S → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      Amplitudes (R := Unit) (ls.toFinset.filter q) ρ (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (pairHamiltonian ι (ls.toFinset.filter q) HB H) 1)
        fun _ => listOp P q ls := by
  classical
  set A := ls.toFinset.filter q with hA
  have : Nonempty A := hne.to_subtype
  have hg0 : ∀ a : A × A, 0 ≤ g a.1 a.2 := fun a =>
    (norm_nonneg _).trans (hH.norm_term_le _ a.1.property _ a.2.property 0 ⟨le_rfl, zero_le_one⟩)
  have hev : IsEventPeriod (listOp P q ls) A HB (fun a : A × A => H a.1 a.2)
      (fun a => {(a.1 : S), (a.2 : S)}) (fun a => g a.1 a.2) 2 ρ := by
    refine ⟨hρ0, hρ1, two_pos, hH.isHermitian_bath, hH.continuous_bath,
      fun a => hH.isHermitian_term _ a.1.property _ a.2.property,
      fun a => hH.continuous_term _ a.1.property _ a.2.property,
      fun a => hH.mem_term _ a.1.property _ a.2.property, fun a => ?_, fun a => card_le_two,
      fun a => hH.norm_term_le _ a.1.property _ a.2.property, fun l => ?_⟩
    · exact insert_subset a.1.property (singleton_subset_iff.2 a.2.property)
    · by_cases hlA : l ∈ A
      · refine le_trans ?_ (hsum l)
        rw [sum_filter]
        calc _ ≤ ∑ a : A × A, ((if a.1 = ⟨l, hlA⟩ then g a.1 a.2 else 0) +
              if a.2 = ⟨l, hlA⟩ then g a.1 a.2 else 0) := by
              refine sum_le_sum fun a _ => ?_
              have h0 := hg0 a
              by_cases h3 : l ∈ ({(a.1 : S), (a.2 : S)} : Finset S)
              · rw [ite_eq_left h3]
                rcases mem_insert.1 h3 with h4 | h4
                · rw [ite_eq_left (Subtype.ext h4.symm : a.1 = ⟨l, hlA⟩)]
                  split_ifs <;> linarith
                · rw [ite_eq_left (Subtype.ext (mem_singleton.1 h4).symm : a.2 = ⟨l, hlA⟩)]
                  split_ifs <;> linarith
              · rw [ite_eq_right h3]
                split_ifs <;> linarith
          _ = ∑ s : A, g l s + ∑ s : A, g s l := by
              rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
              congr 1
              · rw [sum_eq_single ⟨l, hlA⟩] <;> simp +contextual
              · rw [sum_eq_single ⟨l, hlA⟩] <;> simp +contextual
          _ = _ := by
              rw [sum_add_distrib, sum_coe_sort A fun s => g l s, sum_coe_sort A fun s => g s l]
      · rw [filter_eq_empty_iff.2, sum_empty]
        · positivity
        · intro a _ h
          rcases mem_insert.1 h with h | h
          · exact hlA (h ▸ a.1.property)
          · exact hlA (mem_singleton.1 h ▸ a.2.property)
  obtain ⟨K, hK⟩ := amplitudes_events hP hl hev
  have hE : eventHamiltonian ι HB (fun a : A × A => H a.1 a.2) = pairHamiltonian ι A HB H := by
    funext t
    unfold eventHamiltonian pairHamiltonian
    rw [Fintype.sum_prod_type, ← sum_coe_sort A]
    exact congrArg _ (sum_congr rfl fun s _ => sum_coe_sort A fun s' => H s s' t)
  exact ⟨K, hE ▸ hK⟩

end PeriodEvents
