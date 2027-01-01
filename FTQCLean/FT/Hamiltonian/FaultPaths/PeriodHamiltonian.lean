/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Limit
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodAmplitudes
import FTQCLean.Pauli.Matrix.Qubit

/-!
# Noise periods with a Hamiltonian

In a period of length `1` the qubits and the environment evolve with the Hamiltonian
`1 ⊗ HB t + ∑ s, H s t`. The term `H s t = ∑ x, P s x ⊗ h s t x` acts on the qubits of the location
`s` and on the environment; the `P s x` are Pauli operators. All terms act at the same time, and
they need not commute, because the environment is common.

* `spanAlgebra`: the sums of Pauli errors on `Φ` times operators on the environment are an algebra.
* `switchedEvolution_mem`: the evolution with interactions only at the locations in `Ξ` is in the
  algebra of `Ξ`. It is a limit of products, and the algebra is closed.
* `amplitudes_hamiltonian`: **the evolution of a period is a sum over fault paths with locally
  bounded amplitudes**, with the rate `η`, if all terms have norm at most `η`.

The fault paths and their bound are Lemma 15.6 of D. Gottesman, *Surviving as a Quantum Computer in
a Classical World*, in the form of `FT/Hamiltonian/NonMarkovian/Limit.lean`; the source is P.
Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218. New is that the amplitude of a fault
path is a sum of errors at its locations.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies PeriodAmplitudes NonMarkovianModel
  NonMarkovianLimit
open scoped Kronecker Matrix.Norms.L2Operator

namespace PeriodHamiltonian

variable {S X ι E : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- The operator of the system for the coefficients `v` at the locations of a list with `q`. -/
noncomputable def listOp (P : S → X → Pauli ι) (q : S → Prop) [DecidablePred q] (ls : List S)
    (v : S → X → ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  (ls.map fun s => if q s then ∑ x, v s x • Pauli.toMatrix (P s x) else 1).prod

/-- Pauli operators that are additive up to phases. -/
structure IsLabelling (P : S → X → Pauli ι) : Prop where
  zero : ∀ s, P s 0 = 1
  add : ∀ s a b, (P s (a + b)).toSymp = (P s a).toSymp + (P s b).toSymp

variable {P : S → X → Pauli ι} {q : S → Prop} [DecidablePred q] {ls : List S}

/-- The Pauli operator of a choice of errors. -/
def listPauli (P : S → X → Pauli ι) (q : S → Prop) [DecidablePred q] (ls : List S) (ω : S → X) :
    Pauli ι := (ls.map fun s => if q s then P s (ω s) else 1).prod

omit [Fintype S] [DecidableEq S] [AddCommGroup X] in
theorem listOp_basis (ω : S → X) :
    listOp P q ls (basis ω) = Pauli.toMatrix (listPauli P q ls ω) := by
  rw [listOp, listPauli, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  rw [Function.comp_apply]
  split_ifs
  · rw [sum_eq_single_of_mem (ω s) (mem_univ _) fun x _ hx => by simp [basis, hx]]
    simp [basis]
  · rw [map_one]

omit [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [DecidableEq ι] in
theorem listPauli_zero (hP : IsLabelling P) : listPauli P q ls 0 = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact hP.zero s
  · rfl

omit [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [DecidableEq ι] in
theorem toSymp_listPauli_add (hP : IsLabelling P) (ω ω' : S → X) :
    (listPauli P q ls (ω + ω')).toSymp =
      (listPauli P q ls ω * listPauli P q ls ω').toSymp := by
  rw [GenPauli.toSymp_mul]
  unfold listPauli
  induction ls with
  | nil => simp
  | cons s ls ih =>
    simp only [List.map_cons, List.prod_cons, GenPauli.toSymp_mul, ih]
    split_ifs
    · rw [Pi.add_apply, hP.add]; abel
    · rw [GenPauli.toSymp_one]; abel

omit [Fintype S] [DecidableEq S] in
/-- Products of errors are errors, up to a phase. -/
theorem listOp_mul (hP : IsLabelling P) (ω ω' : S → X) : ∃ c : ℂ,
    listOp P q ls (basis ω) * listOp P q ls (basis ω') = c • listOp P q ls (basis (ω + ω')) := by
  obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 (toSymp_listPauli_add (q := q) (ls := ls) hP ω ω')
  refine ⟨Pauli.phaseChar a, ?_⟩
  rw [listOp_basis, listOp_basis, listOp_basis, ← map_mul, ha, map_mul, Pauli.toMatrix,
    GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- **The algebra of the errors on `Φ`** with operators on the environment. -/
noncomputable def spanAlgebra (E : Type) [Fintype E] [DecidableEq E] (hP : IsLabelling P)
    (q : S → Prop) [DecidablePred q] (ls : List S) (Φ : Finset S) :
    Subalgebra ℂ (Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) :=
  (faultSpan E (listOp P q ls) Φ).toSubalgebra
    (by
      have h := mem_faultSpan (E := E) (f := listOp P q ls) (Φ := Φ) (ω := 0) (fun _ _ => rfl) 1
      rwa [listOp_basis, listPauli_zero hP, map_one, one_kronecker_one] at h)
    (by
      intro M N hM hN
      induction hM using Submodule.span_induction with
      | mem M hM =>
        obtain ⟨ω, B, hω, rfl⟩ := hM
        induction hN using Submodule.span_induction with
        | mem N hN =>
          obtain ⟨ω', B', hω', rfl⟩ := hN
          obtain ⟨c, hc⟩ := listOp_mul (q := q) (ls := ls) hP ω ω'
          rw [← mul_kronecker_mul, hc, smul_kronecker]
          exact Submodule.smul_mem _ c (mem_faultSpan (fun s hs => by
            rw [Pi.add_apply, hω s hs, hω' s hs, add_zero]) _)
        | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
        | add N N' _ _ h h' => rw [Matrix.mul_add]; exact Submodule.add_mem _ h h'
        | smul c N _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h
      | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
      | add M M' _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
      | smul c M _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h)

omit [Fintype S] [DecidableEq S] in
theorem mem_spanAlgebra {hP : IsLabelling P} {Φ : Finset S}
    {M : Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} :
    M ∈ spanAlgebra E hP q ls Φ ↔ M ∈ faultSpan E (listOp P q ls) Φ := Iff.rfl

omit [Fintype S] [DecidableEq S] in
/-- The operator of one location. -/
theorem term_mem (hP : IsLabelling P) (hl : ls.Nodup) {s : S} (hs : s ∈ ls) (hq : q s)
    {Φ : Finset S} (hΦ : s ∈ Φ) (B : X → Matrix E E ℂ) :
    ∑ x, Pauli.toMatrix (P s x) ⊗ₖ B x ∈ spanAlgebra E hP q ls Φ := by
  classical
  refine Subalgebra.sum_mem _ fun x _ => ?_
  have h1 : listPauli P q ls (Pi.single s x) = P s x := by
    clear hΦ
    unfold listPauli
    induction ls with
    | nil => exact absurd hs List.not_mem_nil
    | cons t ls ih =>
      obtain ⟨h2, h3⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.prod_cons]
      rcases eq_or_ne t s with rfl | hne
      · have h4 : (ls.map fun u => if q u then P u ((Pi.single t x : S → X) u) else 1).prod =
            1 := by
          refine List.prod_eq_one fun y hy => ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
          have : u ≠ t := fun h => h2 (h ▸ hu)
          rw [Pi.single_eq_of_ne this, hP.zero, ite_self]
        rw [h4, mul_one, ite_eq_left hq, Pi.single_eq_same]
      · rw [ih h3 ((List.mem_cons.1 hs).resolve_left hne.symm), Pi.single_eq_of_ne hne, hP.zero,
          ite_self, one_mul]
  have h2 := mem_faultSpan (E := E) (f := listOp P q ls) (Φ := Φ) (ω := Pi.single s x)
    (fun t ht => Pi.single_eq_of_ne (fun h => ht (by rw [h]; exact hΦ)) _) (B x)
  rwa [listOp_basis, h1] at h2

omit [Fintype S] [DecidableEq S] in
theorem bath_mem (hP : IsLabelling P) (Φ : Finset S) (B : Matrix E E ℂ) :
    (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ B ∈ spanAlgebra E hP q ls Φ := by
  have h := mem_faultSpan (E := E) (f := listOp P q ls) (Φ := Φ) (ω := 0) (fun _ _ => rfl) B
  rwa [listOp_basis, listPauli_zero hP, map_one] at h

/-! ### Evolutions in a closed algebra -/

section Closed

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {𝒜 : Subalgebra ℂ A}

omit [Nontrivial A] in
theorem stepExp_mem (h𝒜 : IsClosed (𝒜 : Set A)) {h : A} (hh : h ∈ 𝒜) (Δ : ℝ) :
    stepExp h Δ ∈ 𝒜 := by
  exact h𝒜.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) _)
    (Filter.Eventually.of_forall fun _ => 𝒜.sum_mem fun n _ =>
      𝒜.smul_mem (𝒜.pow_mem (𝒜.smul_mem hh _) n) _)

omit [Nontrivial A] in
theorem tprod_mem {f : ℕ → A} (N : ℕ) (h : ∀ k < N, f k ∈ 𝒜) : tprod f N ∈ 𝒜 := by
  induction N with
  | zero => exact 𝒜.one_mem
  | succ N ih => exact 𝒜.mul_mem (h N (by omega)) (ih fun k hk => h k (by omega))

theorem timeOrderedExp_mem (h𝒜 : IsClosed (𝒜 : Set A)) {H : ℝ → A}
    (hH : ContinuousOn H (Set.Icc 0 1)) (hm : ∀ t, H t ∈ 𝒜) : timeOrderedExp H 1 ∈ 𝒜 :=
  h𝒜.mem_of_tendsto (tendsto_riemann zero_le_one hH)
    (Filter.Eventually.of_forall fun N => tprod_mem N fun _ _ => stepExp_mem h𝒜 (hm _) _)

/-- **The evolution with a self-adjoint Hamiltonian is unitary.** -/
theorem timeOrderedExp_star_mul {H : ℝ → A} (hH : ContinuousOn H (Set.Icc 0 1))
    (hs : ∀ t, IsSelfAdjoint (H t)) : star (timeOrderedExp H 1) * timeOrderedExp H 1 = 1 := by
  have h1 := tendsto_riemann zero_le_one hH
  have h2 := (h1.star).mul h1
  refine tendsto_nhds_unique h2 (Filter.Tendsto.congr (fun N => ?_) tendsto_const_nhds)
  have h3 : riemann H 1 N ∈ unitary A := by
    have key : ∀ (g : ℕ → A) (n : ℕ), (∀ k, g k ∈ unitary A) → tprod g n ∈ unitary A := by
      intro g n hg
      induction n with
      | zero => exact one_mem _
      | succ n ih => exact mul_mem (hg n) ih
    exact key _ N fun k => stepExp_mem_unitary (hs _) _
  exact (Unitary.mem_iff.1 h3).1.symm

end Closed

omit [Fintype S] [DecidableEq S] in
theorem isClosed_spanAlgebra (hP : IsLabelling P) (Φ : Finset S) :
    IsClosed (spanAlgebra E hP q ls Φ : Set (Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ)) :=
  Submodule.isClosed_of_finiteDimensional (faultSpan E (listOp P q ls) Φ)

/-- The operator norm bounds the norms of vectors. -/
theorem bounded_of_norm_le {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {c : ℝ}
    (h : ‖M‖ ≤ c) : Bounded c fun _ : Unit => M := by
  have hsq : ∀ y : n → ℂ, (star y ⬝ᵥ y).re = ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ ^ 2 := by
    intro y
    rw [← nsq_unit, nsq_eq, EuclideanSpace.norm_sq_eq]
    simp
  refine ⟨(norm_nonneg _).trans h, fun x => ?_⟩
  rw [nsq_unit, hsq, hsq, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)).trans (by gcongr)

/-! ### The amplitudes of a period -/

/-- The term of the Hamiltonian of a location. -/
noncomputable def term (P : S → X → Pauli ι) (h : S → ℝ → X → Matrix E E ℂ) (s : S) (t : ℝ) :
    Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := ∑ x, Pauli.toMatrix (P s x) ⊗ₖ h s t x

/-- The Hamiltonian of a period with the locations `A`. -/
noncomputable def hamiltonian (P : S → X → Pauli ι) (A : Finset S) (HB : ℝ → Matrix E E ℂ)
    (h : S → ℝ → X → Matrix E E ℂ) (t : ℝ) : Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ :=
  (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB t + ∑ s ∈ A, term P h s t

/-- **The conditions for the Hamiltonian of a period** with the locations `A`: all terms are
continuous and self-adjoint, and the terms of the locations have norm at most `η`. There is no
condition on the size of the Hamiltonian `HB` of the environment. -/
structure IsPeriod (P : S → X → Pauli ι) (A : Finset S) (HB : ℝ → Matrix E E ℂ)
    (h : S → ℝ → X → Matrix E E ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  isHermitian_bath : ∀ t, (HB t).IsHermitian
  continuous_bath : Continuous HB
  isHermitian_term : ∀ s ∈ A, ∀ t, (term P h s t).IsHermitian
  continuous_term : ∀ s ∈ A, ∀ x, Continuous fun t => h s t x
  norm_term_le : ∀ s ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖term P h s t‖ ≤ η

omit [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] in
theorem continuous_kronecker (C : Matrix (ι → F2) (ι → F2) ℂ) {B : ℝ → Matrix E E ℂ}
    (hB : Continuous B) : Continuous fun t => C ⊗ₖ B t :=
  continuous_matrix fun _ _ => continuous_const.mul (hB.matrix_elem _ _)

variable [Nonempty S] [Nonempty E]

omit [Fintype S] in
/-- **The evolution of a period is a sum over fault paths with locally bounded amplitudes.** -/
theorem amplitudes_hamiltonian [Finite S] (hP : IsLabelling P) (hl : ls.Nodup)
    {HB : ℝ → Matrix E E ℂ} {h : S → ℝ → X → Matrix E E ℂ} {η : ℝ}
    (hH : IsPeriod P (ls.toFinset.filter q) HB h η) :
    ∃ K : Finset S → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      Amplitudes (R := Unit) (ls.toFinset.filter q) η (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (hamiltonian P (ls.toFinset.filter q) HB h) 1)
          fun _ => listOp P q ls := by
  classical
  have := Fintype.ofFinite S
  set A := ls.toFinset.filter q with hA
  have hmemA : ∀ {s}, s ∈ A → s ∈ ls ∧ q s := fun hs =>
    ⟨List.mem_toFinset.1 (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card S = r + 1 :=
    ⟨Fintype.card S - 1, by have := Fintype.card_pos (α := S); omega⟩
  let e : S ≃ Fin (r + 1) := (Fintype.equivFin S).trans (finCongr hr)
  let HS' : ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun _ => 0
  let HB' : ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun t =>
    (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB t
  let h' : Fin (r + 1) → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ := fun a t =>
    if e.symm a ∈ A then term P h (e.symm a) t else 0
  let cloc : ℕ → Fin (r + 1) → S := fun _ a => e.symm a
  have hcS : Continuous HS' := continuous_const
  have hcB : Continuous HB' := continuous_kronecker 1 hH.continuous_bath
  have hct : ∀ s ∈ A, Continuous (term P h s) := fun s hs =>
    continuous_finsetSum _ fun x _ => continuous_kronecker _ (hH.continuous_term s hs x)
  have hch : ∀ a, Continuous (h' a) := fun a => by
    by_cases ha : e.symm a ∈ A
    · simpa only [h', ha, ite_true] using hct _ ha
    · simpa only [h', ha, ite_false] using continuous_const
  have hsS : ∀ t, IsSelfAdjoint (HS' t) := fun _ => IsSelfAdjoint.zero _
  have hsB : ∀ t, IsSelfAdjoint (HB' t) := fun t => by
    change (_ ⊗ₖ _)ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, (hH.isHermitian_bath t).eq]
  have hsh : ∀ a t, IsSelfAdjoint (h' a t) := fun a t => by
    by_cases ha : e.symm a ∈ A
    · simp only [h', ha, ite_true]; exact hH.isHermitian_term _ ha t
    · simp only [h', ha, ite_false]; exact IsSelfAdjoint.zero _
  have hη : ∀ a, ∀ t ∈ Set.Icc (0 : ℝ) ((1 : ℕ) : ℝ), ‖h' a t‖ ≤ η := fun a t ht => by
    by_cases ha : e.symm a ∈ A
    · simp only [h', ha, ite_true]
      exact hH.norm_term_le _ ha t (by simpa using ht)
    · simp only [h', ha, ite_false, norm_zero]; exact hH.nonneg
  let W := limitW HS' HB' h' cloc 1
  have hbound := isLocallyBounded_limitW (cloc := cloc) le_rfl hsS hsB hsh hcS.continuousOn
    hcB.continuousOn (fun a => (hch a).continuousOn) hη
  have hcount : ∀ s, locCount cloc 1 s = 1 := fun s => by
    unfold locCount
    rw [card_eq_one]
    refine ⟨(0, e s), ext fun ⟨j, a⟩ => ?_⟩
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true, mem_singleton, cloc,
      Prod.mk.injEq, Nat.lt_one_iff, Equiv.symm_apply_eq]
  -- the Hamiltonian
  have hsumh : ∀ (Ξ : Finset S) t, ∑ a, (if e.symm a ∈ Ξ then h' a t else 0) =
      ∑ s ∈ Ξ ∩ A, term P h s t := by
    intro Ξ t
    rw [e.symm.sum_comp fun s => if s ∈ Ξ then (if s ∈ A then term P h s t else 0) else 0,
      ← sum_filter, ← sum_filter, filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext s; simp
  have htotal : ∑ Φ, W Φ = timeOrderedExp (hamiltonian P A HB h) 1 := by
    have h1 := sum_limitW (cloc := cloc) le_rfl hcS.continuousOn hcB.continuousOn
      fun a => (hch a).continuousOn
    rw [Nat.cast_one] at h1
    refine h1.trans (congrArg (fun H => timeOrderedExp H 1) (funext fun t => ?_))
    have h2 := hsumh univ t
    simp only [mem_univ, ite_true, univ_inter] at h2
    rw [h2]
    change 0 + HB' t + _ = _
    rw [zero_add]; rfl
  -- the evolution with interactions only in `Ξ`
  have hswitch : ∀ (Ξ Φ : Finset S), Ξ ∩ A ⊆ Φ →
      switchedEvolution HS' HB' h' cloc 1 Ξ ∈ spanAlgebra E hP q ls Φ := by
    intro Ξ Φ hΞ
    have h3 : (fun t => ∑ i, blockTerms HS' HB' h' cloc Ξ 0 i t) = fun t =>
        HB' (((0 : ℕ) : ℝ) + t) + ∑ s ∈ Ξ ∩ A, term P h s (((0 : ℕ) : ℝ) + t) := by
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
    · exact (hcB.comp hadd).add (continuous_finsetSum _ fun s hs =>
        (hct s (mem_inter.1 hs).2).comp hadd)
    · refine Subalgebra.add_mem _ (bath_mem hP Φ _) (Subalgebra.sum_mem _ fun s hs => ?_)
      obtain ⟨h4, h5⟩ := hmemA (mem_inter.1 hs).2
      exact term_mem hP hl h4 h5 (hΞ hs) _
  have hsumW : ∀ Q ⊆ A, ∑ Φ ∈ A.powerset with Q ⊆ Φ, ∑ Φ' with Φ' ∩ A = Φ ∩ A, W Φ' =
      ∑ Φ' with Q ⊆ Φ', W Φ' := by
    intro Q hQ
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ' : Finset S => Q ⊆ Φ')
      (t := A.powerset.filter fun Φ => Q ⊆ Φ) (g := fun Φ' => Φ' ∩ A) fun Φ' hΦ' =>
        mem_filter.2 ⟨mem_powerset.2 inter_subset_right,
          subset_inter (mem_filter.1 hΦ').2 hQ⟩]
    refine sum_congr rfl fun Φ hΦ => sum_congr ?_ fun _ _ => rfl
    obtain ⟨h4, h5⟩ := mem_filter.1 hΦ
    ext Φ'
    simp only [mem_filter, mem_univ, true_and]
    rw [inter_eq_left.2 (mem_powerset.1 h4)]
    exact ⟨fun h6 => ⟨(h6 ▸ h5 : Q ⊆ Φ' ∩ A).trans inter_subset_left, h6⟩, fun h6 => h6.2⟩
  refine ⟨fun Φ => ∑ Φ' with Φ' ∩ A = Φ ∩ A, W Φ', fun _ => ?_, fun Φ => ?_, fun Φ _ => ?_,
    fun Q hQ => ?_, fun _ => ?_, ?_⟩
  · exact (expansion_list (0 : X) (fun s x => Pauli.toMatrix (P s x)) q hl).depends
  · funext _
    simp only [inter_assoc, inter_self]
  · refine Submodule.sum_mem _ fun Φ' hΦ' => ?_
    have h4 := (mem_filter.1 hΦ').2
    change limitW HS' HB' h' cloc 1 Φ' ∈ spanAlgebra E hP q ls (Φ ∩ A)
    unfold limitW
    refine Subalgebra.sum_mem _ fun Ξ hΞ => Subalgebra.zsmul_mem _ (hswitch Ξ _ ?_) _
    rw [← h4]
    exact inter_subset_inter_right (mem_powerset.1 hΞ)
  · rw [funext fun _ : Unit => hsumW Q hQ]
    refine bounded_of_norm_le ((hbound Q).trans (le_of_eq ?_))
    simp only [hcount, Nat.cast_one, one_mul, prod_const]
  · have h4 := hsumW ∅ (empty_subset _)
    simp only [empty_subset, filter_true] at h4
    rw [h4, htotal]
  · refine preserves_of_isometry ?_
    refine timeOrderedExp_star_mul (Continuous.continuousOn ?_) fun t => ?_
    · exact hcB.add (continuous_finsetSum _ hct)
    · exact (hsB t).add (isSelfAdjoint_sum _ fun s hs => hH.isHermitian_term s hs t)

end PeriodHamiltonian
