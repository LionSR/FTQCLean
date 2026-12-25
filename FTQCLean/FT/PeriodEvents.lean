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
  time step; here it is proved for the limit of continuous time, with a different norm for every
  term. The condition on the sum is one for each time, as in eq. (5) of the source.
* `amplitudes_pairs`: the case of pairs of locations.
* `amplitudes_gates`, `amplitudes_pairs_gates`: the same during gates of finite duration. The gates
  have a Hamiltonian `∑ s, G s t`, where `G s t` acts on the qubits of the location `s` only. The
  evolution of gates and noise together is the ideal evolution of the gates, followed by an operator
  with locally bounded amplitudes.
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
    (hsh : ∀ a t, IsSelfAdjoint (h a t)) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, #(supp a) ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsum : ∀ l, ∀ t ∈ Set.Icc (0 : ℝ) ((1 : ℕ) : ℝ),
      ∑ a with l ∈ supp a, ‖h (e a) t‖ ≤ ρ ^ m) (Q : Finset S) {K : ℕ} (hK : 1 ≤ K) :
    ‖∑ F with Q ⊆ F.biUnion supp, fineW HS HB h (fun _ a => e.symm a) 1 K F‖ ≤ ρ ^ #Q := by
  classical
  have := Fintype.ofFinite S
  set M := fineEvolution (r := r) HS HB 1 K
  set loc := fineLoc (r := r) (fun _ a => e.symm a) 1 K with hloc
  set X := fun k : Fin (1 * K * (r + 1)) => fineX h 1 K k
  have hM : ∀ y, ‖M y‖ ≤ ∏ k, ‖y k‖ :=
    norm_interleavedProduct_le fun k => norm_fineG_le HS HB hsS hsB k
  have hX : ∀ k, ‖X k‖ ≤ 1 := fun k => norm_stepExp_le_one (hsh _ _) _
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hloc' : ∀ k, e (loc k) = slot r k := fun k => by rw [hloc]; simp [fineLoc]
  have hstep : ∀ k, ‖X k - 1‖ ≤ 1 / K * ‖h (e (loc k)) (ftime r 1 K k)‖ := fun k => by
    rw [hloc' k, ← fineΔ_eq (D := 1) le_rfl]
    exact norm_stepExp_sub_one_le' (hsh _ _) (by rw [fineΔ_eq le_rfl]; positivity)
  -- the terms of one fine time step
  have hR : ∀ l, ∑ k with l ∈ supp (loc k), ‖X k - 1‖ ≤ ρ ^ m := by
    intro l
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun k => l ∈ supp (loc k))
      (t := range (1 * K)) (g := fun k : Fin (1 * K * (r + 1)) => fstep r (1 * K) k)
      fun k _ => mem_range.2 (fstep_lt k (by omega))]
    have h1 : ∀ n ∈ range (1 * K), ∑ k ∈ (univ.filter fun k => l ∈ supp (loc k)).filter
        fun k : Fin (1 * K * (r + 1)) => fstep r (1 * K) k = n, ‖X k - 1‖ ≤ 1 / K * ρ ^ m := by
      intro n _
      set s := (univ.filter fun k => l ∈ supp (loc k)).filter
        fun k : Fin (1 * K * (r + 1)) => fstep r (1 * K) k = n
      have hinj : Set.InjOn loc s := fun k hk k' hk' h2 => by
        have h3 := (mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm
        have h4 := congrArg Fin.val ((hloc' k).symm.trans ((congrArg e h2).trans (hloc' k')))
        have h5 := fstep_lt k (by omega : 1 ≤ 1 * K)
        have h6 := Nat.div_lt_of_lt_mul (k.isLt.trans_eq (mul_comm _ _))
        have h7 := Nat.div_lt_of_lt_mul (k'.isLt.trans_eq (mul_comm _ _))
        unfold fstep at h3
        change (k : ℕ) % (r + 1) = k' % (r + 1) at h4
        have h8 : (k : ℕ) / (r + 1) = k' / (r + 1) := by omega
        exact Fin.ext (by rw [← Nat.div_add_mod k (r + 1), h8, h4, Nat.div_add_mod])
      by_cases hs : s.Nonempty
      · obtain ⟨k₀, hk₀⟩ := hs
        have ht : ∀ k ∈ s, ftime r 1 K k = ftime r 1 K k₀ := fun k hk => by
          unfold ftime
          rw [(mem_filter.1 hk).2, (mem_filter.1 hk₀).2]
        calc _ ≤ ∑ k ∈ s, 1 / K * ‖h (e (loc k)) (ftime r 1 K k₀)‖ :=
              sum_le_sum fun k hk => ht k hk ▸ hstep k
          _ = 1 / K * ∑ a ∈ s.image loc, ‖h (e a) (ftime r 1 K k₀)‖ := by
              rw [sum_image hinj, mul_sum]
          _ ≤ 1 / K * ρ ^ m := by
              refine mul_le_mul_of_nonneg_left (le_trans ?_
                (hsum l _ (ftime_mem le_rfl hK k₀))) (by positivity)
              refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => norm_nonneg _
              obtain ⟨k, hk, rfl⟩ := mem_image.1 ha
              exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hk).1).2⟩
      · rw [not_nonempty_iff_eq_empty.1 hs, sum_empty]
        positivity
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, card_range, one_mul, nsmul_eq_mul]
    field_simp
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
    (hch : ∀ a, Continuous (h a)) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, #(supp a) ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsum : ∀ l, ∀ t ∈ Set.Icc (0 : ℝ) ((1 : ℕ) : ℝ),
      ∑ a with l ∈ supp a, ‖h (e a) t‖ ≤ ρ ^ m) (Q : Finset S) :
    ‖∑ F with Q ⊆ F.biUnion supp, limitW HS HB h (fun _ a => e.symm a) 1 F‖ ≤ ρ ^ #Q := by
  have hlim : Filter.Tendsto (fun K : ℕ => ‖∑ F with Q ⊆ F.biUnion supp,
      fineW HS HB h (fun _ a => e.symm a) 1 K F‖) Filter.atTop
        (nhds ‖∑ F with Q ⊆ F.biUnion supp, limitW HS HB h (fun _ a => e.symm a) 1 F‖) :=
    (tendsto_finsetSum _ fun F _ => tendsto_fineW le_rfl hcS.continuousOn hcB.continuousOn
      (fun a => (hch a).continuousOn) F).norm
  refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun K hK => ?_⟩)
  exact norm_sum_cover_fineW_le e supp hsS hsB hsh hm0 hm hρ0 hρ1 hsum Q hK

end Cover

/-! ### Evolutions with commuting parts -/

section Factor

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {𝒜 : Subalgebra ℂ A} {a b H : ℝ → A}

omit [Nontrivial A] in
theorem tprod_mul_of_commute {f g : ℕ → A} (h : ∀ j k, Commute (f j) (g k)) (N : ℕ) :
    tprod (fun k => f k * g k) N = tprod f N * tprod g N := by
  have h1 : ∀ n k, Commute (tprod f n) (g k) := by
    intro n k
    induction n with
    | zero => exact Commute.one_left _
    | succ n ih => exact (h n k).mul_left ih
  induction N with
  | zero => simp
  | succ N ih =>
    rw [tprod_succ, tprod_succ, tprod_succ, ih, mul_assoc, mul_assoc, ← mul_assoc (g N),
      ← (h1 N N).eq, mul_assoc]

/-- **Two parts of a Hamiltonian that commute at all times** evolve separately. -/
theorem timeOrderedExp_add (ha : Continuous a) (hb : Continuous b)
    (hc : ∀ s t, Commute (a s) (b t)) :
    timeOrderedExp (fun t => a t + b t) 1 = timeOrderedExp a 1 * timeOrderedExp b 1 := by
  refine tendsto_nhds_unique (tendsto_riemann zero_le_one (ha.add hb).continuousOn)
    (((tendsto_riemann zero_le_one ha.continuousOn).mul
      (tendsto_riemann zero_le_one hb.continuousOn)).congr fun N => ?_)
  unfold riemann
  rw [← tprod_mul_of_commute fun j k => ?_]
  · refine tprod_congr fun k _ => ?_
    unfold stepExp
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    rw [smul_add, NormedSpace.exp_add_of_commute]
    exact ((hc _ _).smul_left _).smul_right _
  · exact (((hc _ _).smul_left _).smul_right _).exp

/-- The adjoint of an evolution in a closed algebra is in the algebra. -/
theorem star_timeOrderedExp_mem (h𝒜 : IsClosed (𝒜 : Set A)) (hH : Continuous H)
    (hs : ∀ t, IsSelfAdjoint (H t)) (hm : ∀ t, H t ∈ 𝒜) : star (timeOrderedExp H 1) ∈ 𝒜 := by
  refine h𝒜.mem_of_tendsto (tendsto_riemann zero_le_one hH.continuousOn).star
    (Filter.Eventually.of_forall fun N => ?_)
  have h1 : ∀ (f : ℕ → A) (n : ℕ), (∀ k, star (f k) ∈ 𝒜) → star (tprod f n) ∈ 𝒜 := by
    intro f n hf
    induction n with
    | zero => rw [NonMarkovianModel.tprod_zero, star_one]; exact 𝒜.one_mem
    | succ n ih => rw [tprod_succ, star_mul]; exact 𝒜.mul_mem ih (hf n)
  refine h1 _ N fun k => ?_
  have h2 : ∀ (h : A) (Δ : ℝ), IsSelfAdjoint h → star (stepExp h Δ) = stepExp h (-Δ) := by
    intro h Δ hh
    unfold stepExp
    rw [NormedSpace.star_exp, star_smul, hh.star_eq]
    congr 2
    simp
  rw [h2 _ _ (hs _)]
  exact stepExp_mem h𝒜 (hm _) _

end Factor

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
sum of Pauli errors at the locations in `supp a` times operators on the environment. At each time
the norms of the terms that touch any one location have a sum of at most `ρ ^ m`. -/
structure IsEventPeriod (f : (S → X → ℂ) → Matrix (ι → F2) (ι → F2) ℂ) (A : Finset S)
    (HB : ℝ → Matrix E E ℂ) (H : Ev → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ)
    (supp : Ev → Finset S) (m : ℕ) (ρ : ℝ) : Prop where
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
  sum_le : ∀ l, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ a with l ∈ supp a, ‖H a t‖ ≤ ρ ^ m

omit [DecidableEq S] [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] in
theorem faultSpan_mono {f : (S → X → ℂ) → Matrix (ι → F2) (ι → F2) ℂ} {Φ Φ' : Finset S}
    (h : Φ ⊆ Φ') : faultSpan E f Φ ≤ faultSpan E f Φ' :=
  Submodule.span_mono fun _ ⟨ω, B, hω, e⟩ => ⟨ω, B, fun s hs => hω s fun h' => hs (h h'), e⟩

/-- The Hamiltonian of the gates, on qubits and environment. -/
noncomputable def gateHamiltonian (E : Type) [Fintype E] [DecidableEq E] (A : Finset S)
    (G : S → ℝ → Matrix (ι → F2) (ι → F2) ℂ) (t : ℝ) :
    Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := ∑ s ∈ A, G s t ⊗ₖ (1 : Matrix E E ℂ)

/-- **The conditions for the Hamiltonians of the gates of a period.** `G s t` is a sum of the Pauli
operators of the location `s`, and commutes with those of the other locations. Its norm is not
bounded. -/
structure IsGatePeriod (P : S → X → Pauli ι) (A : Finset S)
    (G : S → ℝ → Matrix (ι → F2) (ι → F2) ℂ) : Prop where
  isHermitian : ∀ s ∈ A, ∀ t, (G s t).IsHermitian
  continuous : ∀ s ∈ A, Continuous (G s)
  mem : ∀ s ∈ A, ∀ t, G s t ∈ Submodule.span ℂ (Set.range fun x => Pauli.toMatrix (P s x))
  commute : ∀ s ∈ A, ∀ t, ∀ s' ∈ A, s' ≠ s → ∀ x, Commute (G s t) (Pauli.toMatrix (P s' x))

namespace IsGatePeriod

variable {G : S → ℝ → Matrix (ι → F2) (ι → F2) ℂ}

omit [DecidableEq S] in
theorem gate_mem (hP : IsLabelling P) (hl : ls.Nodup) {s : S} (hs : s ∈ ls) (hq : q s)
    {M : Matrix (ι → F2) (ι → F2) ℂ}
    (hM : M ∈ Submodule.span ℂ (Set.range fun x => Pauli.toMatrix (P s x))) {Φ : Finset S}
    (hΦ : s ∈ Φ) : M ⊗ₖ (1 : Matrix E E ℂ) ∈ spanAlgebra E hP q ls Φ := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨x, rfl⟩ := hM
    have h := term_mem (E := E) (q := q) hP hl hs hq hΦ fun y => if y = x then 1 else 0
    rwa [sum_eq_single_of_mem x (mem_univ _) fun y _ hy => by
      rw [ite_eq_right hy, kronecker_zero], ite_eq_left rfl] at h
  | zero => rw [zero_kronecker]; exact Subalgebra.zero_mem _
  | add M N _ _ h h' => rw [add_kronecker]; exact Subalgebra.add_mem _ h h'
  | smul c M _ h => rw [smul_kronecker]; exact Subalgebra.smul_mem _ h c

/-- A gate commutes with all errors at other locations. -/
theorem commute_of_notMem (hP : IsLabelling P) (hG : IsGatePeriod P (ls.toFinset.filter q) G)
    {s : S} (hs : s ∈ ls.toFinset.filter q) (t : ℝ) {Φ : Finset S} (hΦ : s ∉ Φ)
    {M : Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} (hM : M ∈ spanAlgebra E hP q ls Φ) :
    Commute (G s t ⊗ₖ (1 : Matrix E E ℂ)) M := by
  change M ∈ faultSpan E (listOp P q ls) Φ at hM
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨ω, B, hω, rfl⟩ := hM
    have h : Commute (G s t) (listOp P q ls (basis ω)) := by
      rw [listOp_basis, listPauli, map_list_prod, List.map_map]
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hy
      rw [Function.comp_apply]
      split_ifs with hq
      · rcases eq_or_ne s' s with rfl | hne
        · rw [hω s' hΦ, hP.zero, map_one]; exact Commute.one_right _
        · exact hG.commute s hs t s' (mem_filter.2 ⟨List.mem_toFinset.2 hs', hq⟩) hne _
      · rw [map_one]; exact Commute.one_right _
    change _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.eq, Matrix.one_mul, Matrix.mul_one]
  | zero => exact Commute.zero_right _
  | add M N _ _ h h' => exact h.add_right h'
  | smul c M _ h => exact h.smul_right c

end IsGatePeriod

variable [Nonempty E] [Nonempty Ev]

/-- **Noise during gates of finite duration.** The evolution with the Hamiltonian of the gates and
the noise, after the inverse of the evolution of the gates alone, is a sum over fault paths with
locally bounded amplitudes. The strength of the gates is arbitrary. -/
theorem amplitudes_gates [Finite S] (hP : IsLabelling P) (hl : ls.Nodup)
    {HB : ℝ → Matrix E E ℂ} {H : Ev → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    {supp : Ev → Finset S} {m : ℕ} {ρ : ℝ}
    (hH : IsEventPeriod (listOp P q ls) (ls.toFinset.filter q) HB H supp m ρ)
    {G : S → ℝ → Matrix (ι → F2) (ι → F2) ℂ} (hG : IsGatePeriod P (ls.toFinset.filter q) G) :
    ∃ K : Finset S → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      Amplitudes (R := Unit) (ls.toFinset.filter q) ρ (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (fun t => gateHamiltonian E (ls.toFinset.filter q) G t +
            eventHamiltonian ι HB H t) 1 *
          star (timeOrderedExp (gateHamiltonian E (ls.toFinset.filter q) G) 1))
        fun _ => listOp P q ls := by
  classical
  have := Fintype.ofFinite S
  set A := ls.toFinset.filter q with hA
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card Ev = r + 1 :=
    ⟨Fintype.card Ev - 1, by have := Fintype.card_pos (α := Ev); omega⟩
  let e : Ev ≃ Fin (r + 1) := (Fintype.equivFin Ev).trans (finCongr hr)
  let HS' : ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := gateHamiltonian E A G
  let HB' : ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun t =>
    (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB t
  let h' : Fin (r + 1) → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun a => H (e.symm a)
  let cloc : ℕ → Fin (r + 1) → Ev := fun _ a => e.symm a
  have hcG : ∀ s ∈ A, Continuous fun t => G s t ⊗ₖ (1 : Matrix E E ℂ) := fun s hs =>
    continuous_matrix fun _ _ => ((hG.continuous s hs).matrix_elem _ _).mul continuous_const
  have hsG : ∀ s ∈ A, ∀ t, IsSelfAdjoint (G s t ⊗ₖ (1 : Matrix E E ℂ)) := fun s hs t => by
    change (_ ⊗ₖ _)ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, (hG.isHermitian s hs t).eq]
  have hcS : Continuous HS' := continuous_finsetSum _ hcG
  have hcB : Continuous HB' := continuous_kronecker 1 hH.continuous_bath
  have hch : ∀ a, Continuous (h' a) := fun a => hH.continuous_term _
  have hsS : ∀ t, IsSelfAdjoint (HS' t) := fun t => isSelfAdjoint_sum _ fun s hs => hsG s hs t
  have hsB : ∀ t, IsSelfAdjoint (HB' t) := fun t => by
    change (_ ⊗ₖ _)ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, (hH.isHermitian_bath t).eq]
  have hsh : ∀ a t, IsSelfAdjoint (h' a t) := fun a t => hH.isHermitian_term _ t
  -- the ideal gates
  set C := timeOrderedExp HS' 1 with hC
  have hCC : star C * C = 1 := timeOrderedExp_star_mul hcS.continuousOn hsS
  have hCn : ‖star C‖ ≤ 1 := by
    refine (CStarRing.norm_of_mem_unitary (Unitary.mem_iff.2 ⟨?_, ?_⟩)).le
    · rw [star_star]; exact mul_eq_one_comm.1 hCC
    · rw [star_star]; exact hCC
  let W := limitW HS' HB' h' cloc 1
  have hbound : ∀ Q : Finset S, ‖∑ F with Q ⊆ F.biUnion supp, W F‖ ≤ ρ ^ #Q :=
    norm_sum_cover_limitW_le e supp hsS hsB hsh hcS hcB hch hH.pos hH.card_supp hH.nonneg
      hH.le_one fun l t ht => by
        have h1 : ∀ a, h' (e a) = H a := fun a => congrArg H (e.symm_apply_apply a)
        simp only [h1]
        exact hH.sum_le l t (by simpa using ht)
  have hsumh : ∀ (Ξ : Finset Ev) t, ∑ a, (if e.symm a ∈ Ξ then h' a t else 0) =
      ∑ a ∈ Ξ, H a t := by
    intro Ξ t
    rw [e.symm.sum_comp fun a => if a ∈ Ξ then H a t else 0, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext a; simp
  have htotal : ∑ F, W F = timeOrderedExp (fun t => HS' t + eventHamiltonian ι HB H t) 1 := by
    have h1 := sum_limitW (cloc := cloc) le_rfl hcS.continuousOn hcB.continuousOn
      fun a => (hch a).continuousOn
    rw [Nat.cast_one] at h1
    refine h1.trans (congrArg (fun H => timeOrderedExp H 1) (funext fun t => ?_))
    have h2 := hsumh univ t
    simp only [mem_univ, ite_true] at h2
    rw [h2]
    exact add_assoc _ _ _
  have hswitch : ∀ (Ξ : Finset Ev) (Φ : Finset S), Ξ.biUnion supp ⊆ Φ →
      switchedEvolution HS' HB' h' cloc 1 Ξ * star C ∈ spanAlgebra E hP q ls Φ := by
    intro Ξ Φ hΞ
    -- the gates in `Φ` and the other gates
    set a₀ := fun t => ∑ s ∈ A with s ∈ Φ, G s t ⊗ₖ (1 : Matrix E E ℂ) with ha₀
    set b := fun t => ∑ s ∈ A with s ∉ Φ, G s t ⊗ₖ (1 : Matrix E E ℂ) with hb
    set a := fun t => a₀ t + (HB' t + ∑ a ∈ Ξ, H a t) with ha
    have hS : ∀ t, HS' t = a₀ t + b t := fun t => (sum_filter_add_sum_filter_not _ _ _).symm
    have hca₀ : Continuous a₀ := continuous_finsetSum _ fun s hs => hcG s (mem_filter.1 hs).1
    have hcb : Continuous b := continuous_finsetSum _ fun s hs => hcG s (mem_filter.1 hs).1
    have hca : Continuous a :=
      hca₀.add (hcB.add (continuous_finsetSum _ fun a _ => hH.continuous_term a))
    have hma₀ : ∀ t, a₀ t ∈ spanAlgebra E hP q ls Φ := fun t =>
      Subalgebra.sum_mem _ fun s hs => by
        obtain ⟨h4, h5⟩ := mem_filter.1 hs
        obtain ⟨h6, h7⟩ := mem_filter.1 h4
        exact IsGatePeriod.gate_mem hP hl (List.mem_toFinset.1 h6) h7 (hG.mem s h4 t) h5
    have hma : ∀ t, a t ∈ spanAlgebra E hP q ls Φ := fun t => by
      refine Subalgebra.add_mem _ (hma₀ t) (Subalgebra.add_mem _ (bath_mem hP Φ _)
        (Subalgebra.sum_mem _ fun a ha => ?_))
      exact faultSpan_mono ((subset_biUnion_of_mem supp ha).trans hΞ) (hH.mem_term a _)
    have hcomm : ∀ M ∈ spanAlgebra E hP q ls Φ, ∀ t, Commute M (b t) := fun M hM t =>
      Commute.sum_right _ _ _ fun s hs =>
        (hG.commute_of_notMem hP (mem_filter.1 hs).1 t (mem_filter.1 hs).2 hM).symm
    have h3 : (fun t => ∑ i, blockTerms HS' HB' h' cloc Ξ 0 i t) = fun t => a t + b t := by
      funext t
      unfold blockTerms
      rw [sum_fullTerms, hsumh, Nat.cast_zero, zero_add, hS]
      simp only [ha]
      abel
    have h4 : switchedEvolution HS' HB' h' cloc 1 Ξ = timeOrderedExp a 1 * timeOrderedExp b 1 := by
      unfold switchedEvolution
      rw [tprod_succ, NonMarkovianModel.tprod_zero, mul_one, h3]
      exact timeOrderedExp_add hca hcb fun s t => hcomm _ (hma s) t
    have h5 : C = timeOrderedExp a₀ 1 * timeOrderedExp b 1 := by
      rw [hC, funext hS]
      exact timeOrderedExp_add hca₀ hcb fun s t => hcomm _ (hma₀ s) t
    have h6 : timeOrderedExp b 1 * star (timeOrderedExp b 1) = 1 :=
      mul_eq_one_comm.1 (timeOrderedExp_star_mul hcb.continuousOn fun t =>
        isSelfAdjoint_sum _ fun s hs => hsG s (mem_filter.1 hs).1 t)
    rw [h4, h5, star_mul, mul_assoc, ← mul_assoc (timeOrderedExp b 1), h6, one_mul]
    refine Subalgebra.mul_mem _ (timeOrderedExp_mem (isClosed_spanAlgebra hP Φ)
      hca.continuousOn hma) (star_timeOrderedExp_mem (isClosed_spanAlgebra hP Φ) hca₀
        (fun t => isSelfAdjoint_sum _ fun s hs => hsG s (mem_filter.1 hs).1 t) hma₀)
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
  refine ⟨fun Φ => (∑ F with F.biUnion supp = Φ ∩ A, W F) * star C, fun _ => ?_, fun Φ => ?_,
    fun Φ _ => ?_,
    fun Q hQ => ?_, fun _ => ?_, ?_⟩
  · exact (expansion_list (0 : X) (fun s x => Pauli.toMatrix (P s x)) q hl).depends
  · funext _
    simp only [inter_assoc, inter_self]
  · dsimp only
    rw [sum_mul]
    refine Submodule.sum_mem _ fun F hF => ?_
    have h4 := (mem_filter.1 hF).2
    change limitW HS' HB' h' cloc 1 F * star C ∈ spanAlgebra E hP q ls (Φ ∩ A)
    unfold limitW
    rw [sum_mul]
    refine Subalgebra.sum_mem _ fun Ξ hΞ => ?_
    rw [smul_mul_assoc]
    refine Subalgebra.zsmul_mem _ (hswitch Ξ _ ?_) _
    rw [← h4]
    exact biUnion_subset_biUnion_of_subset_left _ (mem_powerset.1 hΞ)
  · rw [funext fun _ : Unit => (sum_mul _ _ _).symm.trans (congrArg (· * star C) (hsumW Q hQ))]
    exact bounded_of_norm_le ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hCn).trans (hbound Q)))
  · have h4 := hsumW ∅ (empty_subset _)
    simp only [empty_subset, filter_true] at h4
    rw [← sum_mul, h4, htotal]
  · refine preserves_of_isometry ?_
    have h5 : ∀ V : Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ, star V * V = 1 →
        star (V * star C) * (V * star C) = 1 := fun V hV => by
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (star V), hV, one_mul]
      exact mul_eq_one_comm.1 hCC
    refine h5 _ (timeOrderedExp_star_mul (Continuous.continuousOn ?_) fun t => ?_)
    · exact hcS.add (hcB.add (continuous_finsetSum _ fun a _ => hH.continuous_term a))
    · exact (hsS t).add ((hsB t).add (isSelfAdjoint_sum _ fun a _ => hH.isHermitian_term a t))

omit [Nonempty Ev] [Fintype Ev] [DecidableEq X] [AddCommGroup X] [DecidableEq S] [Fintype X] in
theorem isGatePeriod_zero (P : S → X → Pauli ι) (A : Finset S) :
    IsGatePeriod P A fun _ _ => 0 where
  isHermitian _ _ _ := conjTranspose_zero
  continuous _ _ := continuous_const
  mem _ _ _ := Submodule.zero_mem _
  commute _ _ _ _ _ _ _ := Commute.zero_left _

omit [Nonempty Ev] [Fintype Ev] [DecidableEq S] in
/-- Without gates the ideal evolution is trivial. -/
theorem timeOrderedExp_gate_zero (A : Finset S)
    (V : ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) :
    timeOrderedExp (fun t => gateHamiltonian E A (fun _ _ => 0) t + V t) 1 *
      star (timeOrderedExp (gateHamiltonian (ι := ι) E A fun _ _ => 0) 1) =
        timeOrderedExp V 1 := by
  have h : gateHamiltonian (ι := ι) E A (fun _ _ => 0) = fun _ => 0 := by
    funext t; simp [gateHamiltonian]
  rw [h, timeOrderedExp_const _ zero_le_one]
  simp [stepExp]

/-- **The evolution of a period with interactions of several locations is a sum over fault paths
with locally bounded amplitudes.** -/
theorem amplitudes_events [Finite S] (hP : IsLabelling P) (hl : ls.Nodup)
    {HB : ℝ → Matrix E E ℂ} {H : Ev → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    {supp : Ev → Finset S} {m : ℕ} {ρ : ℝ}
    (hH : IsEventPeriod (listOp P q ls) (ls.toFinset.filter q) HB H supp m ρ) :
    ∃ K : Finset S → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      Amplitudes (R := Unit) (ls.toFinset.filter q) ρ (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (eventHamiltonian ι HB H) 1) fun _ => listOp P q ls := by
  obtain ⟨K, hK⟩ := amplitudes_gates hP hl hH (isGatePeriod_zero P _)
  simp only [timeOrderedExp_gate_zero] at hK
  exact ⟨K, hK⟩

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
/-- **Noise with interactions of pairs during gates of finite duration** has locally bounded
amplitudes. The rate `ρ` is the square root of the total strength of the terms at a location. -/
theorem amplitudes_pairs_gates [Finite S] (hP : IsLabelling P) (hl : ls.Nodup)
    (hne : (ls.toFinset.filter q).Nonempty) {HB : ℝ → Matrix E E ℂ}
    {H : S → S → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} {g : S → S → ℝ}
    (hH : IsPairPeriod (listOp P q ls) (ls.toFinset.filter q) HB H g) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hsum : ∀ l, ∑ s ∈ ls.toFinset.filter q, (g l s + g s l) ≤ ρ ^ 2)
    {G : S → ℝ → Matrix (ι → F2) (ι → F2) ℂ} (hG : IsGatePeriod P (ls.toFinset.filter q) G) :
    ∃ K : Finset S → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      Amplitudes (R := Unit) (ls.toFinset.filter q) ρ (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (fun t => gateHamiltonian E (ls.toFinset.filter q) G t +
            pairHamiltonian ι (ls.toFinset.filter q) HB H t) 1 *
          star (timeOrderedExp (gateHamiltonian E (ls.toFinset.filter q) G) 1))
        fun _ => listOp P q ls := by
  classical
  set A := ls.toFinset.filter q with hA
  have : Nonempty A := hne.to_subtype
  have hg0 : ∀ a : A × A, 0 ≤ g a.1 a.2 := fun a =>
    (norm_nonneg _).trans (hH.norm_term_le _ a.1.property _ a.2.property 0 ⟨le_rfl, zero_le_one⟩)
  have hev : IsEventPeriod (listOp P q ls) A HB (fun a : A × A => H a.1 a.2)
      (fun a => {(a.1 : S), (a.2 : S)}) 2 ρ := by
    refine ⟨hρ0, hρ1, two_pos, hH.isHermitian_bath, hH.continuous_bath,
      fun a => hH.isHermitian_term _ a.1.property _ a.2.property,
      fun a => hH.continuous_term _ a.1.property _ a.2.property,
      fun a => hH.mem_term _ a.1.property _ a.2.property, fun a => ?_, fun a => card_le_two,
      fun l t ht => (sum_le_sum fun a _ =>
        hH.norm_term_le _ a.1.property _ a.2.property t ht).trans ?_⟩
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
  obtain ⟨K, hK⟩ := amplitudes_gates hP hl hev hG
  have hE : eventHamiltonian ι HB (fun a : A × A => H a.1 a.2) = pairHamiltonian ι A HB H := by
    funext t
    unfold eventHamiltonian pairHamiltonian
    rw [Fintype.sum_prod_type, ← sum_coe_sort A]
    exact congrArg _ (sum_congr rfl fun s _ => sum_coe_sort A fun s' => H s s' t)
  exact ⟨K, hE ▸ hK⟩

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
  obtain ⟨K, hK⟩ := amplitudes_pairs_gates hP hl hne hH hρ0 hρ1 hsum (isGatePeriod_zero P _)
  simp only [timeOrderedExp_gate_zero] at hK
  exact ⟨K, hK⟩

end PeriodEvents
