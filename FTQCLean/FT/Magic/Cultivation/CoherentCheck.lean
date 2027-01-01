/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.TransversalCheck
import FTQCLean.FT.Postselection.CoherentAcceptance

/-!
# The cultivation check stage under coherent noise with a bath

Magic state cultivation (Gidney, Shutty and Jones, arXiv:2409.17595) checks a magic state by
measuring a transversal logical Clifford `M` and keeping only the outcome `+1`. Its analysis is
for depolarizing noise. This file bounds the check stage under **coherent noise with a bath**
(memory, correlations): every fault is an operator, and the bath is any inner product space.
* The library's fault distance `Cultivation.run_postselect`, extended to a bath
  (`proj_mul_mem_corr`), gives that fault paths with at most `t` faults leave the checked state.
* The acceptance bound of `FTQCLean.FT.Postselection.CoherentAcceptance` does the rest.

## The model (`CultivationCoherent.Stage`)

* **Checks.** The checks are **ideal projectors** onto the outcome `+1`. Misreported outcomes are
  not covered; the library treats them in its own model (`Cultivation.run_append_checks`).
* **Slots.** The noise is carried by **single-site slots**. A slot is the identity on the sites
  and an isometry on the bath, plus a fault on its site and the bath (or such an operator times
  `M`, a hook fault) of operator norm at most `q`. Every slot is a contraction.
* Fault distance is counted in slots, so a code of distance `t + 1` tolerates `t` faulty slots.

## The result (`CultivationCoherent.Stage.stage_bound`)

The stage has `L = n + 1` locations, including the checks. The input is the magic state `ψ` with
`Mψ = ψ`, in a code of distance `t + 1`, tensored with a unit bath vector. If
`(1 + q) ^ L - 1 < 1`:
* the accepted output `v` has norm at least `1 - ((1 + q) ^ L - 1)`;
* `v / ‖v‖` is within `C(L, t + 1) (2 e q) ^ (t + 1) / (1 - ((1 + q) ^ L - 1))` of a correct
  output, whose components along code states are those of the checked state tensored with a
  bath vector.

The distance is an amplitude relative to the accepted norm. The infidelity is its square, of
order `q ^ (2 (t + 1))`.

**Size.** The bound needs `L q ≲ ln 2`, roughly `q ≲ 10⁻³` for a stage of about 700 locations,
so it is informative only for small stages or small coherent amplitudes. For larger `L q` it
becomes vacuous, as it must: with a bath, long postselected stages can accept only failing runs
(`FTQCLean.FT.Postselection.CoherentNoThreshold`).

**Comparison.** A coherent amplitude `q` corresponds to a Pauli probability `p ≈ q²`, so the order
`q ^ (2 (t + 1)) ≈ p ^ (t + 1)` is the same exponent as the depolarizing analysis, with crude
constants. This is not a statement about the numbers of Gidney, Shutty and Jones.

## Not covered

* Misreported outcomes, and multi-site slots.
* The grafting and escape stages.
* The T-gate implementation of the check: `M` is an abstract transversal involution.

Sources: C. Gidney, N. Shutty and C. Jones, arXiv:2409.17595, Sections 2-3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 15.2.
-/

open Matrix Finset

namespace CultivationCoherent

open Cultivation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The space of sites and bath: functions from the configurations of the sites to the bath. -/
abbrev Sp (X : ι → Type*) (H : Type*) :=
  PiLp 2 fun _ : (∀ i, X i) => H

/-- **A matrix on the sites tensored with an operator on the bath.** -/
noncomputable def tens (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) (B : H →L[ℂ] H) :
    Sp X H →L[ℂ] Sp X H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : (∀ i, X i) => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun x =>
      ∑ y, A x y • (B ∘L PiLp.proj (𝕜 := ℂ) 2 (fun _ : (∀ i, X i) => H) y)

theorem tens_apply (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) (B : H →L[ℂ] H) (Ψ : Sp X H)
    (x : ∀ i, X i) : tens A B Ψ x = ∑ y, A x y • B (Ψ y) := by
  simp [tens]

theorem tens_mul (A A' : Matrix (∀ i, X i) (∀ i, X i) ℂ) (B B' : H →L[ℂ] H) :
    tens A B * tens A' B' = tens (A * A') (B ∘L B') := by
  ext Ψ x
  rw [mul_apply_eq_comp, tens_apply, tens_apply]
  simp only [tens_apply, map_sum, map_smul, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem tens_add (A A' : Matrix (∀ i, X i) (∀ i, X i) ℂ) (B : H →L[ℂ] H) :
    tens (A + A') B = tens A B + tens A' B := by
  ext Ψ x
  simp [tens_apply, add_smul, sum_add_distrib]

theorem tens_smul (c : ℂ) (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) (B : H →L[ℂ] H) :
    tens (c • A) B = c • tens A B := by
  ext Ψ x
  simp [tens_apply, smul_sum, smul_smul]

/-- The product vector `ψ ⊗ h`. -/
noncomputable def vecT (ψ : (∀ i, X i) → ℂ) (h : H) : Sp X H := WithLp.toLp 2 fun x => ψ x • h

theorem tens_vecT (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) (B : H →L[ℂ] H) (ψ : (∀ i, X i) → ℂ)
    (h : H) : tens A B (vecT ψ h) = vecT (A *ᵥ ψ) (B h) := by
  ext x
  simp [tens_apply, vecT, mulVec, dotProduct, sum_smul, smul_smul]

theorem norm_vecT (ψ : (∀ i, X i) → ℂ) (h : H) :
    ‖vecT ψ h‖ ^ 2 = (∑ x, ‖ψ x‖ ^ 2) * ‖h‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp [vecT, norm_smul, mul_pow]

/-- The component of a state along a vector `φ` of the sites: a vector of the bath. -/
noncomputable def comp (φ : (∀ i, X i) → ℂ) (Ψ : Sp X H) : H := ∑ x, star (φ x) • Ψ x

theorem comp_vecT (φ χ : (∀ i, X i) → ℂ) (h : H) : comp φ (vecT χ h) = (star φ ⬝ᵥ χ) • h := by
  simp [comp, vecT, dotProduct, smul_smul, sum_smul]

variable [∀ i, DecidableEq (X i)]

theorem tens_one_one :
    tens (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ) (ContinuousLinearMap.id ℂ H) = 1 := by
  ext Ψ x
  simp [tens_apply, Matrix.one_apply, ite_smul]

/-! ### The operators of the check span, tensored with the bath -/

variable (M : Matrix (∀ i, X i) (∀ i, X i) ℂ)

/-- The span of `A ⊗ B` with `A` in the check span of `S` (faults on `S`, or on `S` times the
check, with any action on the bath). -/
noncomputable def algS (S : Finset ι) : Submodule ℂ (Sp X H →L[ℂ] Sp X H) :=
  Submodule.span ℂ {T | ∃ A B, A ∈ checkSpan M S ∧ T = tens A B}

variable {M}

omit [∀ i, DecidableEq (X i)] in
theorem tens_mem_algS {S : Finset ι} {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hA : A ∈ checkSpan M S) (B : H →L[ℂ] H) : tens A B ∈ algS (H := H) M S :=
  Submodule.subset_span ⟨A, B, hA, rfl⟩

omit [∀ i, DecidableEq (X i)] in
theorem checkSpan_mono {S S' : Finset ι} (h : S ⊆ S') : checkSpan M S ≤ checkSpan M S' := by
  refine Submodule.span_mono fun B hB => ?_
  obtain ⟨A, hA, hB⟩ := hB
  exact ⟨A, hA.mono h, hB⟩

omit [∀ i, DecidableEq (X i)] in
theorem algS_mono {S S' : Finset ι} (h : S ⊆ S') : algS (H := H) M S ≤ algS M S' := by
  refine Submodule.span_mono fun T hT => ?_
  obtain ⟨A, B, hA, rfl⟩ := hT
  exact ⟨A, B, checkSpan_mono h hA, rfl⟩

/-- `algS` is closed under products. -/
theorem mul_mem_algS (hM : IsTransversalCheck M) {S : Finset ι} {T T' : Sp X H →L[ℂ] Sp X H}
    (hT : T ∈ algS M S) (hT' : T' ∈ algS M S) : T * T' ∈ algS M S := by
  induction hT using Submodule.span_induction with
  | mem T₁ h₁ =>
    obtain ⟨A, B, hA, rfl⟩ := h₁
    induction hT' using Submodule.span_induction with
    | mem T₂ h₂ =>
      obtain ⟨A', B', hA', rfl⟩ := h₂
      rw [tens_mul]
      exact tens_mem_algS (Cultivation.mul_mem hM hA hA') _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-! ### The check projector is a contraction -/

omit [∀ i, DecidableEq (X i)] in
theorem inner_tens_left (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) (Ψ Φ : Sp X H) :
    inner ℂ (tens A (ContinuousLinearMap.id ℂ H) Ψ) Φ =
      inner ℂ Ψ (tens Aᴴ (ContinuousLinearMap.id ℂ H) Φ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tens_apply, ContinuousLinearMap.id_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, conjTranspose_apply, RCLike.star_def]
  exact sum_comm

theorem inner_tens_unitary {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hU : Uᴴ * U = 1) (Ψ : Sp X H) :
    inner ℂ (tens U (ContinuousLinearMap.id ℂ H) Ψ) (tens U (ContinuousLinearMap.id ℂ H) Ψ) =
      inner ℂ Ψ Ψ := by
  rw [inner_tens_left, ← mul_apply_eq_comp, tens_mul, hU, ContinuousLinearMap.id_comp,
    tens_one_one, one_apply_eq_self]

theorem norm_tens_unitary {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hU : Uᴴ * U = 1) (Ψ : Sp X H) :
    ‖tens U (ContinuousLinearMap.id ℂ H) Ψ‖ = ‖Ψ‖ := by
  have h := inner_tens_unitary hU Ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖tens U (ContinuousLinearMap.id ℂ H) Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The ideal check, the projector onto the outcome `+1`, is a contraction. -/
theorem norm_tens_proj_le (hM : IsTransversalCheck M) :
    ‖tens (GaugeFixing.proj M) (ContinuousLinearMap.id ℂ H)‖ ≤ 1 := by
  have hU : Mᴴ * M = 1 := by rw [hM.herm, hM.sq]
  have hsplit : tens (GaugeFixing.proj M) (ContinuousLinearMap.id ℂ H) =
      (1 / 2 : ℂ) • (1 + tens M (ContinuousLinearMap.id ℂ H)) := by
    rw [GaugeFixing.proj, tens_smul, tens_add, tens_one_one]
  rw [hsplit]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ => ?_
  rw [smul_apply, add_apply, one_apply_eq_self, norm_smul, one_mul]
  calc ‖(1 / 2 : ℂ)‖ * ‖Ψ + tens M (ContinuousLinearMap.id ℂ H) Ψ‖
      ≤ (1 / 2) * (‖Ψ‖ + ‖Ψ‖) := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_tens_unitary hU])
    _ = ‖Ψ‖ := by ring

/-! ### Faults on fewer than `d` sites leave the checked state -/

variable (M) in
/-- **The correct outputs**: states whose components along the code states are those of the
checked state `P ψ` tensored with a vector of the bath. -/
noncomputable def corr (Q : QCode (∀ i, X i)) (ψ : (∀ i, X i) → ℂ) : Submodule ℂ (Sp X H) where
  carrier := {Ψ | ∃ h', ∀ φ ∈ Q, comp φ Ψ = (star φ ⬝ᵥ (GaugeFixing.proj M *ᵥ ψ)) • h'}
  add_mem' := fun ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ => ⟨h₁ + h₂, fun φ hφ => by
    simp only [comp, PiLp.add_apply, smul_add, sum_add_distrib] at h₁' h₂' ⊢
    rw [h₁' φ hφ, h₂' φ hφ]⟩
  zero_mem' := ⟨0, fun φ _ => by simp [comp]⟩
  smul_mem' := fun c Ψ ⟨h', hh⟩ => ⟨c • h', fun φ hφ => by
    simp only [comp, PiLp.smul_apply] at hh ⊢
    simp_rw [smul_comm (star (φ _)) c]
    rw [← Finset.smul_sum, hh φ hφ, smul_comm]⟩

/-- **The bath-extended fault distance of the check** (`Cultivation.run_postselect` with a bath):
an operator of the check span of `S`, `#S < d`, with any action on the bath, followed by the check
`+1`, maps a code state `ψ ⊗ h` to a correct output. -/
theorem proj_mul_mem_corr (hM : IsTransversalCheck M) {Q : QCode (∀ i, X i)}
    (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q) {d : ℕ} (hQ : QCode.DistGE Q d) {S : Finset ι}
    (hS : S.card < d) {T : Sp X H →L[ℂ] Sp X H} (hT : T ∈ algS M S)
    {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) (h : H) :
    (tens (GaugeFixing.proj M) (ContinuousLinearMap.id ℂ H) * T) (vecT ψ h) ∈ corr M Q ψ := by
  induction hT using Submodule.span_induction with
  | mem T₁ h₁ =>
    obtain ⟨A, B, hA, rfl⟩ := h₁
    obtain ⟨c, hc⟩ := proj_mul_postselect hM hMQ (hQ S hS) hA hψ
    refine ⟨c • B h, fun φ hφ => ?_⟩
    rw [tens_mul, tens_vecT, comp_vecT, hc φ hφ, ContinuousLinearMap.id_comp, smul_smul,
      mul_comm]
  | zero => rw [mul_zero, zero_apply]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add, add_apply]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_apply]
    exact Submodule.smul_mem _ c hx

/-! ### The check stage with a bath -/

variable (M) (H) in
/-- **A check stage under coherent noise with a bath.** Its `n + 1` locations are listed from the
last in time (index `0`) to the first. A location is either an ideal check (`kind l = none`), the
projector onto the outcome `+1` of `M`, or a *slot* on one site `s` (`kind l = some s`), whose
ideal action is the identity on the sites and an isometry `A l` on the bath, and whose faulty
part `D l` acts on the site `s` and the bath (or is such an operator times `M`, a hook fault),
with norm at most `q`. The last location is a check. -/
structure Stage (q : ℝ) (n : ℕ) where
  kind : Fin (n + 1) → Option ι
  last_check : kind 0 = none
  A : Fin (n + 1) → H →L[ℂ] H
  isometry_A : ∀ l h, ‖A l h‖ = ‖h‖
  D : Fin (n + 1) → Sp X H →L[ℂ] Sp X H
  D_check : ∀ l, kind l = none → D l = 0
  D_slot : ∀ l s, kind l = some s → D l ∈ algS M {s}
  norm_D_le : ∀ l, ‖D l‖ ≤ q
  norm_V_le : ∀ l s, kind l = some s → ‖D l + tens 1 (A l)‖ ≤ 1

namespace Stage

variable {q : ℝ} {n : ℕ}

/-- The ideal part of a location. -/
noncomputable def G (N : Stage H M q n) (l : Fin (n + 1)) : Sp X H →L[ℂ] Sp X H :=
  (N.kind l).elim (tens (GaugeFixing.proj M) (ContinuousLinearMap.id ℂ H))
    fun _ => tens 1 (N.A l)

theorem G_of_none (N : Stage H M q n) {l : Fin (n + 1)} (h : N.kind l = none) :
    N.G l = tens (GaugeFixing.proj M) (ContinuousLinearMap.id ℂ H) := by simp [G, h]

theorem G_of_some (N : Stage H M q n) {l : Fin (n + 1)} {s : ι} (h : N.kind l = some s) :
    N.G l = tens 1 (N.A l) := by simp [G, h]

/-- The actual operation of a location. -/
noncomputable def V (N : Stage H M q n) (l : Fin (n + 1)) : Sp X H →L[ℂ] Sp X H := N.D l + N.G l

theorem proj_mem_checkSpan (S : Finset ι) : GaugeFixing.proj M ∈ checkSpan M S := by
  have hM : M ∈ checkSpan M S := by
    classical
    have h := mul_mem_checkSpan_of_isSupportedOn (M := M) (Matrix.isSupportedOn_one S)
    rwa [Matrix.one_mul] at h
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ one_mem_checkSpan hM)

/-- Every factor of a fault path lies in `algS` of the sites of its faults. -/
theorem piecewise_mem (N : Stage H M q n) (Φ : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    Φ.piecewise N.D N.G i ∈ algS M (Φ.biUnion fun l => (N.kind l).toFinset) := by
  by_cases hi : i ∈ Φ
  · rw [piecewise_eq_of_mem _ _ _ hi]
    cases hk : N.kind i with
    | none => rw [N.D_check i hk]; exact Submodule.zero_mem _
    | some s =>
      refine algS_mono (singleton_subset_iff.2 (mem_biUnion.2 ⟨i, hi, by simp [hk]⟩))
        (N.D_slot i s hk)
  · rw [piecewise_eq_of_notMem _ _ _ hi]
    cases hk : N.kind i with
    | none => rw [N.G_of_none hk]; exact tens_mem_algS (proj_mem_checkSpan _) _
    | some s => rw [N.G_of_some hk]; exact tens_mem_algS one_mem_checkSpan _

theorem prod_mem_algS (hM : IsTransversalCheck M) {S : Finset ι} :
    ∀ L : List (Sp X H →L[ℂ] Sp X H), (∀ T ∈ L, T ∈ algS M S) → L.prod ∈ algS M S
  | [], _ => by
    rw [List.prod_nil, ← tens_one_one]
    exact tens_mem_algS one_mem_checkSpan _
  | T :: L, hL => by
    rw [List.prod_cons]
    exact mul_mem_algS hM (hL T List.mem_cons_self)
      (prod_mem_algS hM L fun T' h' => hL T' (List.mem_cons_of_mem _ h'))

/-- **Fault paths with fewer than `d` faults give correct outputs.** -/
theorem markovOut_mem_corr (hM : IsTransversalCheck M) {Q : QCode (∀ i, X i)}
    (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q) {d : ℕ} (hQ : QCode.DistGE Q d) (N : Stage H M q n)
    {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) (h : H) {Φ : Finset (Fin (n + 1))} (hΦ : #Φ < d) :
    CoherentPostselection.markovOut N.G N.D (vecT ψ h) Φ ∈ corr M Q ψ := by
  set S := Φ.biUnion fun l => (N.kind l).toFinset
  have hS : S.card < d := by
    refine (card_biUnion_le).trans_lt (lt_of_le_of_lt ?_ hΦ)
    calc ∑ l ∈ Φ, #(N.kind l).toFinset ≤ ∑ _l ∈ Φ, 1 :=
          sum_le_sum fun l _ => by cases N.kind l <;> simp
      _ = #Φ := by simp
  have hrest := prod_mem_algS hM (List.ofFn fun i : Fin n => Φ.piecewise N.D N.G i.succ)
    fun T hT => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hT
      exact N.piecewise_mem Φ i.succ
  simp only [CoherentPostselection.markovOut, MarkovianNoise.markovWeight,
    MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons]
  by_cases h0 : (0 : Fin (n + 1)) ∈ Φ
  · rw [piecewise_eq_of_mem _ _ _ h0, N.D_check 0 N.last_check, zero_mul, zero_apply]
    exact Submodule.zero_mem _
  · rw [piecewise_eq_of_notMem _ _ _ h0, N.G_of_none N.last_check]
    exact proj_mul_mem_corr hM hMQ hQ hS hrest hψ h

/-- **The ideal path keeps the checked state**, with an isometry on the bath. -/
theorem ideal_vecT (N : Stage H M q n) {ψ : (∀ i, X i) → ℂ} (hMψ : M *ᵥ ψ = ψ) :
    ∀ L : List (Sp X H →L[ℂ] Sp X H), (∀ T ∈ L, ∃ l, T = N.G l) →
      ∀ h : H, ∃ h' : H, L.prod (vecT ψ h) = vecT ψ h' ∧ ‖h'‖ = ‖h‖
  | [], _, h => ⟨h, by simp, rfl⟩
  | T :: L, hL, h => by
    obtain ⟨h₁, e₁, n₁⟩ := ideal_vecT N hMψ L (fun T' h' => hL T' (List.mem_cons_of_mem _ h')) h
    obtain ⟨l, rfl⟩ := hL T List.mem_cons_self
    rw [List.prod_cons, mul_apply_eq_comp, e₁]
    cases hk : N.kind l with
    | none =>
      refine ⟨h₁, ?_, n₁⟩
      rw [N.G_of_none hk, tens_vecT, ContinuousLinearMap.id_apply, GaugeFixing.proj, smul_mulVec,
        add_mulVec, one_mulVec, hMψ, ← two_smul ℂ ψ, smul_smul]
      norm_num
    | some s =>
      refine ⟨N.A l h₁, ?_, by rw [N.isometry_A, n₁]⟩
      rw [N.G_of_some hk, tens_vecT, one_mulVec]

/-! ### The bound -/

/-- **The cultivation check stage under coherent noise with a bath.** Let `M` be a transversal
check preserving a code `Q` of distance at least `t + 1`, and let `ψ ∈ Q` be a normalized
`+1` eigenvector of `M`, the magic state checked. Run a check stage of `n + 1` locations (ideal
checks and single-site slots with faults of norm at most `q`, a bath with memory) on `ψ ⊗ h`,
`‖h‖ = 1`, postselecting every check on `+1`. If `(1 + q) ^ (n + 1) - 1 < 1` and
`2 q (n + 1 - t - 1) ≤ t + 1`, then the accepted (unnormalized) output `v` has norm at least
`1 - ((1 + q) ^ (n + 1) - 1)`, and the normalized accepted output is within
`C(n + 1, t + 1) (2 e q) ^ (t + 1) / (1 - ((1 + q) ^ (n + 1) - 1))` of a correct output, whose
components along the code states are those of the checked state tensored with a bath vector. -/
theorem stage_bound [Nontrivial (Sp X H)] (hM : IsTransversalCheck M) {Q : QCode (∀ i, X i)}
    (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q) {t : ℕ} (hQ : QCode.DistGE Q (t + 1)) {q : ℝ} (hq : 0 ≤ q)
    {n : ℕ} (N : Stage H M q n) {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) (hMψ : M *ᵥ ψ = ψ)
    (hψ1 : ∑ x, ‖ψ x‖ ^ 2 = 1) {h : H} (hh : ‖h‖ = 1)
    (hc : (1 + q) ^ (n + 1) - 1 < 1)
    (hsmall : 2 * q * (((n + 1 : ℕ) : ℝ) - t - 1) ≤ t + 1) :
    1 - ((1 + q) ^ (n + 1) - 1) ≤
        ‖MultilinearMap.mkPiAlgebraFin ℂ (n + 1) _ N.V (vecT ψ h)‖ ∧
      Metric.infDist (((‖MultilinearMap.mkPiAlgebraFin ℂ (n + 1) _ N.V (vecT ψ h)‖⁻¹ : ℝ) : ℂ) •
          MultilinearMap.mkPiAlgebraFin ℂ (n + 1) _ N.V (vecT ψ h))
          (corr (H := H) M Q ψ : Set (Sp X H)) ≤
        ((n + 1).choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1) /
          (1 - ((1 + q) ^ (n + 1) - 1)) := by
  set W := CoherentPostselection.markovOut N.G N.D (vecT ψ h) with hWdef
  have hv1 : ‖vecT ψ h‖ = 1 := by
    have := norm_vecT ψ h
    rw [hψ1, hh, one_pow, one_mul] at this
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [this, one_pow])
  have hN : ∀ l, ‖N.D l + N.G l‖ ≤ 1 := fun l => by
    cases hk : N.kind l with
    | none => rw [N.D_check l hk, zero_add, N.G_of_none hk]; exact norm_tens_proj_le hM
    | some s => rw [N.G_of_some hk]; exact N.norm_V_le l s hk
  have hWb := CoherentPostselection.isLocallyBounded_markovOut N.G N.D hN hv1.le
  have hWq : IsLocallyBounded W fun _ => q := fun S =>
    (hWb S).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => N.norm_D_le l)
  have hsum : ∑ Φ, W Φ = MultilinearMap.mkPiAlgebraFin ℂ (n + 1) _ N.V (vecT ψ h) := by
    simp only [hWdef, CoherentPostselection.markovOut, ← sum_apply,
      MarkovianNoise.sum_markovWeight]
    rfl
  -- the ideal path has norm `1`
  have hW0 : ‖W ∅‖ = 1 := by
    obtain ⟨h', e, n'⟩ := N.ideal_vecT hMψ (List.ofFn N.G) (fun T hT => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hT
      exact ⟨l, rfl⟩) h
    simp only [hWdef, CoherentPostselection.markovOut, MarkovianNoise.markovWeight,
      piecewise_empty, MultilinearMap.mkPiAlgebraFin_apply]
    rw [e]
    have := norm_vecT ψ h'
    rw [hψ1, n', hh, one_pow, one_mul] at this
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [this, one_pow])
  -- the accepted norm
  have hlow : 1 - ((1 + q) ^ (n + 1) - 1) ≤ ‖∑ Φ, W Φ‖ := by
    have hsplit := sum_filter_add_sum_filter_not univ (fun Φ : Finset (Fin (n + 1)) => Φ.Nonempty) W
    have hempty : (univ.filter fun Φ : Finset (Fin (n + 1)) => ¬ Φ.Nonempty) = {∅} := by
      ext Φ
      simp [not_nonempty_iff_eq_empty]
    rw [hempty, sum_singleton] at hsplit
    have hne := NonMarkovianThreshold.norm_sum_nonempty_le hWq
    simp only [prod_const, card_univ, Fintype.card_fin] at hne
    rw [← hsplit, add_comm (∑ Φ with Φ.Nonempty, W Φ) (W ∅)]
    have := norm_sub_norm_le (W ∅) (-∑ Φ with Φ.Nonempty, W Φ)
    simp only [sub_neg_eq_add, norm_neg] at this
    linarith
  rw [← hsum]
  refine ⟨hlow, ?_⟩
  have hpos : 0 < 1 - ((1 + q) ^ (n + 1) - 1) := by linarith
  -- the good fault paths give correct outputs
  have hG : (⊤ : Submodule ℂ (Sp X H)).starProjection (∑ Φ with ¬ t + 1 ≤ #Φ, W Φ) ∈
      corr M Q ψ := by
    rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply]
    exact Submodule.sum_mem _ fun Φ hΦ =>
      N.markovOut_mem_corr hM hMQ hQ hψ h (by simpa using hΦ)
  have hinf := CoherentPostselection.infDist_accepted_le (⊤ : Submodule ℂ (Sp X H)) (corr M Q ψ)
    W (fun Φ => t + 1 ≤ #Φ) hG
  simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] at hinf
  have hbad := CoherentPostselection.norm_sum_card_ge_le hWq hq (A := n + 1) (by simp) hsmall
  refine hinf.trans ?_
  calc ‖∑ Φ with t + 1 ≤ #Φ, W Φ‖ / ‖∑ Φ, W Φ‖
      ≤ ((n + 1).choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1) / ‖∑ Φ, W Φ‖ :=
        div_le_div_of_nonneg_right hbad (norm_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos hlow

end Stage

end CultivationCoherent
