/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QubitAMEClassification
import FTQCLean.Classical.Tarry
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Existence, Tensor Closure, and Complete Classification of 4-Qudit `AME(4, d)` States

This module establishes the general uniform-marginal characterization of pure 1-dimensional qudit
quantum codes (`((n, 1, d'))_d`), general tensor-product closure of `AME(n, d)` states across
arbitrary local dimensions `d₁, d₂`, explicit MDS `AME(4, q)` constructions for every prime power
`q ≥ 3`, a kernel-checked real `AME(4, 6)` state (solving Euler's thirty-six officers problem), and
the complete classification of 4-qudit `AME(4, d)` states across **all** local dimensions `d ≥ 2`.

## Main results

* `QCode.isQuditPure_span_singleton_iff_isUniformMarginal`: for a unit vector
  `ψ : (ι → ZMod d) → ℂ`, the 1-dimensional code `span ℂ {ψ}` is pure to distance `d'` iff every
  subset `S : Finset ι` of cardinality `< d'` has maximally mixed reduced density matrix
  `d^{-|S|} I`.
* `QCode.exists_isQuditPure_mul`: **tensor-product closure** of pure 1-dimensional qudit codes —
  if `((n, 1, δ))_{d₁}` and `((n, 1, δ))_{d₂}` exist, then `((n, 1, δ))_{d₁ d₂}` exists (for any
  finite register `ι`, any `δ`, and any `d₁, d₂ ≥ 1`).
* `QCode.exists_ame_four_of_bipartitions`: a 4-qudit vector `ψ : (Fin 4 → ZMod d) → ℂ` spans an
  `AME(4, d)` state (`((4, 1, 3))_d`) whenever its three balanced bipartitions `12|34`, `13|24`,
  `14|23` have maximally mixed marginals `d⁻² I`.
* `QCode.exists_ame_four_of_primePow`: explicit `AME(4, q)` state for every prime power `q ≥ 3`
  via the linear MDS state `|a, b, a + b, a + α b⟩` over `GaloisField p k` (`α ≠ 0, 1`).
* `QCode.exists_ame_four_six`: **real `AME(4, 6)` state (Euler's 36 entangled officers)**,
  implementing Palash Pandya's sparse 60-term real state with entries in `{0, ±1, √2} / √72`
  (arXiv:2610.16673, Table 1 & Proposition 1; resolving Euler's 36 officers problem originally
  solved over `ℂ` by Rather–Burchardt–Bruzda–Rajchel-Mieldzioć–Lakshminarayan–Życzkowski,
  Phys. Rev. Lett. 128, 080507 (2022), arXiv:2104.05122), verified in exact `ℤ[√2]` arithmetic
  with `decide +kernel`.
* `QCode.exists_ame_four_of_hasMOLS`: any pair of mutually orthogonal Latin squares of order `d`
  (`LatinSquares.HasMOLS d 2`) yields an `AME(4, d)` state `|ψ⟩ = d⁻¹ ∑ |a, b, L₁(a,b), L₂(a,b)⟩`.
* `QCode.exists_ame_four` and `QCode.exists_ame_four_iff`: **complete classification of `AME(4, d)`
  for all local dimensions `d ≥ 2`** — combining the Bose–Shrikhande–Parker theorem (`d ≠ 2, 6`),
  `exists_ame_four_six` (`d = 6`), and Higuchi–Sudbery (`three_le_dim_of_ame_four` at `d = 2`),
  an `AME(4, d)` state (`((4, 1, 3))_d`) exists if and only if `3 ≤ d`.
* `QCode.not_hasMOLS_six_and_exists_ame_four_six`: **sharp classical-vs-quantum separation for
  Euler's thirty-six officers problem** — classically no pair of orthogonal Latin squares of order
  `6` exists (Tarry's theorem `LatinSquares.not_hasMOLS_six_two`), whereas quantumly an `AME(4, 6)`
  state exists (`exists_ame_four_six`).

## References

* S. A. Rather, A. Burchardt, W. Bruzda, G. Rajchel-Mieldzioć, A. Lakshminarayan, K. Życzkowski,
  *Thirty-six entangled officers of Euler: Quantum solution to a classically impossible problem*,
  Phys. Rev. Lett. 128, 080507 (2022), arXiv:2104.05122.
* P. Pandya, *Euler's thirty-six officers need not all be entangled: real `AME(4, 6)`, families
  and classification*, arXiv:2610.16673 (2026), Table 1 & Proposition 1.
* F. Huber, M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*,
  Quantum 4, 284 (2020), arXiv:1907.07733.
-/

open Finset Matrix Module

namespace QCode

/-! ### Uniform-marginal characterization of pure 1-dimensional qudit codes -/

section UniformMarginal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]

/-- Combine a configuration on `S` with one on `Sᶜ` into a full configuration `ι → ZMod d`. -/
def mergeCfg (S : Finset ι) (r : {i // i ∈ S} → ZMod d) (c : {i // i ∉ S} → ZMod d) :
    ι → ZMod d :=
  fun i => if h : i ∈ S then r ⟨i, h⟩ else c ⟨i, h⟩

/-- The equivalence splitting `ι → ZMod d` along `S` and `Sᶜ`. -/
def splitCfgEquiv (S : Finset ι) :
    (ι → ZMod d) ≃ ({i // i ∈ S} → ZMod d) × ({i // i ∉ S} → ZMod d) where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun p := mergeCfg S p.fst p.snd
  left_inv x := by funext i; simp only [mergeCfg]; split_ifs <;> rfl
  right_inv p := by
    ext ⟨i, hi⟩
    · simp only [mergeCfg, hi, ↓reduceDIte]
    · simp only [mergeCfg, hi, ↓reduceDIte]

/-- The reduced density matrix of `ψ` on subsystem `S` has maximally mixed form `d^{-|S|} I`. -/
def IsUniformMarginal (ψ : (ι → ZMod d) → ℂ) (S : Finset ι) : Prop :=
  ∀ r r' : {i // i ∈ S} → ZMod d,
    ∑ c : {i // i ∉ S} → ZMod d, ψ (mergeCfg S r c) * star (ψ (mergeCfg S r' c)) =
      if r = r' then ((d : ℂ) ^ S.card)⁻¹ else 0

theorem sum_phaseChar_mul_eq_zero' {a : ZMod d} (ha : a ≠ 0) :
    ∑ x : ZMod d, QuditPauli.phaseChar d (a * x) = 0 := by
  have hne1 : QuditPauli.phaseChar d a ≠ 1 := by
    intro h1
    have h0 : QuditPauli.phaseChar d a = QuditPauli.phaseChar d 0 := by
      rwa [AddChar.map_zero_eq_one]
    exact ha (QuditPauli.phaseChar_injective d h0)
  have hshift : QuditPauli.phaseChar d a * ∑ x : ZMod d, QuditPauli.phaseChar d (a * x) =
      ∑ x : ZMod d, QuditPauli.phaseChar d (a * x) := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ fun x => ?_
    change QuditPauli.phaseChar d a * QuditPauli.phaseChar d (a * x) =
      QuditPauli.phaseChar d (a * (x + 1))
    rw [← AddChar.map_add_eq_mul, mul_add, mul_one, add_comm]
  have hsub : (QuditPauli.phaseChar d a - 1) *
      ∑ x : ZMod d, QuditPauli.phaseChar d (a * x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne1)

private theorem sum_phaseChar_dotProduct_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {z : α → ZMod d} (hz : z ≠ 0) :
    ∑ r : α → ZMod d, QuditPauli.phaseChar d (z ⬝ᵥ r) = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, z i₀ ≠ 0 := Function.ne_iff.1 hz
  let e : (α → ZMod d) ≃ ZMod d × ({j : α // j ≠ i₀} → ZMod d) :=
    { toFun := fun r => (r i₀, fun j => r j.val)
      invFun := fun p j => if h : j = i₀ then p.fst else p.snd ⟨j, h⟩
      left_inv := fun r => by funext j; by_cases h : j = i₀ <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i j; simp [j.property] }
  rw [Fintype.sum_equiv e _ (fun p => QuditPauli.phaseChar d (z ⬝ᵥ e.symm p))
    (fun r => by rw [e.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ (a : ZMod d) (g : {j : α // j ≠ i₀} → ZMod d),
      QuditPauli.phaseChar d (z ⬝ᵥ e.symm (a, g)) =
      QuditPauli.phaseChar d (z i₀ * a) *
        QuditPauli.phaseChar d (∑ j : {j : α // j ≠ i₀}, z j.val * g j) := fun a g => by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [dotProduct, ← add_sum_erase _ _ (mem_univ i₀)]
    congr 1
    · simp [e]
    · refine sum_bij (fun j hj => ⟨j, (mem_erase.1 hj).1⟩) (fun _ _ => mem_univ _)
        (fun j₁ _ j₂ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.val, mem_erase.2 ⟨j.property, mem_univ _⟩, rfl⟩) fun j hj => ?_
      simp [e, (mem_erase.1 hj).1]
  simp_rw [hsplit]
  have hfac : ∑ a : ZMod d, ∑ g : {j : α // j ≠ i₀} → ZMod d,
      QuditPauli.phaseChar d (z i₀ * a) *
        QuditPauli.phaseChar d (∑ j : {j : α // j ≠ i₀}, z j.val * g j) =
      (∑ a : ZMod d, QuditPauli.phaseChar d (z i₀ * a)) *
        (∑ g : {j : α // j ≠ i₀} → ZMod d,
          QuditPauli.phaseChar d (∑ j : {j : α // j ≠ i₀}, z j.val * g j)) := by
    rw [sum_mul]; refine sum_congr rfl fun a _ => (mul_sum ..).symm
  rw [hfac, sum_phaseChar_mul_eq_zero' hi₀, zero_mul]

private theorem sigma_braket_eq (ψ : (ι → ZMod d) → ℂ) (v : Symp ι (ZMod d)) :
    star ψ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ) =
      ∑ s : ι → ZMod d, star (ψ (s + Symp.x v)) *
        (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ s) * ψ s) := by
  simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have happly : ∀ t, QuditPauli.sigma v t s =
      if t = s + Symp.x v then QuditPauli.phaseChar d (Symp.z v ⬝ᵥ s) else 0 := fun t => by
    simp [QuditPauli.sigma, QuditPauli.toMatrix_apply, GenPauli.ofSymp]
  simp_rw [happly]
  rw [sum_eq_single (s + Symp.x v)]
  · simp only [↓reduceIte]; rfl
  · intro t _ ht; simp [ht]
  · simp

private theorem projMatrix_span_singleton {ψ : (ι → ZMod d) → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (Submodule.span ℂ {ψ} : QCode (ι → ZMod d)).projMatrix = vecMulVec ψ (star ψ) := by
  let Q : QCode (ι → ZMod d) := Submodule.span ℂ {ψ}
  apply Matrix.ext_of_mulVec_single
  intro s
  have hmem : ∀ w : (ι → ZMod d) → ℂ, Q.projMatrix *ᵥ w = (star ψ ⬝ᵥ w) • ψ := fun w => by
    have hdecomp : w = (star ψ ⬝ᵥ w) • ψ + (w - (star ψ ⬝ᵥ w) • ψ) := by abel
    have h1 : Q.projMatrix *ᵥ ((star ψ ⬝ᵥ w) • ψ) = (star ψ ⬝ᵥ w) • ψ :=
      Q.projMatrix_mulVec_of_mem (Submodule.smul_mem Q _ (Submodule.subset_span rfl))
    have h2 : Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ) = 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (Q.projMatrix_mulVec_mem (w - (star ψ ⬝ᵥ w) • ψ))
      have hdot0 : star ψ ⬝ᵥ (Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ)) = 0 := by
        rw [Q.star_dotProduct_projMatrix_mulVec (Submodule.subset_span rfl),
          dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, mul_one, sub_self]
      rw [← hc, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hdot0
      rw [← hc, hdot0, zero_smul]
    conv_lhs => rw [hdecomp]
    rw [mulVec_add, h1, h2, add_zero]
  rw [hmem]
  funext t
  simp [vecMulVec_apply, mulVec, dotProduct, Pi.single_apply, mul_comm]

private theorem isQuditPure_span_singleton_iff_braket {ψ : (ι → ZMod d) → ℂ}
    (hnorm : star ψ ⬝ᵥ ψ = 1) {d' : ℕ} :
    QCode.IsQuditPure (Submodule.span ℂ {ψ} : QCode (ι → ZMod d)) d' ↔
      ∀ v : Symp ι (ZMod d), 0 < Symp.weight v → Symp.weight v < d' →
        star ψ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ) = 0 := by
  let Q : QCode (ι → ZMod d) := Submodule.span ℂ {ψ}
  have hproj : Q.projMatrix = vecMulVec ψ (star ψ) := projMatrix_span_singleton hnorm
  rw [Q.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix]
  have hmul : ∀ v : Symp ι (ZMod d),
      Q.projMatrix * QuditPauli.sigma v * Q.projMatrix =
      (star ψ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ)) • vecMulVec ψ (star ψ) := fun v => by
    rw [hproj]
    ext a b
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, mulVec, Pi.star_apply, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  constructor
  · intro h v hpos hlt
    have h0 := h v hpos hlt
    rw [hmul v] at h0
    have htr := congrArg Matrix.trace h0
    have htr_proj : (vecMulVec ψ (star ψ)).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
      rw [← hnorm, dotProduct]
      exact sum_congr rfl fun x _ => mul_comm _ _
    rw [Matrix.trace_smul, htr_proj, smul_eq_mul, mul_one, Matrix.trace_zero] at htr
    exact htr
  · intro h v hpos hlt
    rw [hmul v, h v hpos hlt, zero_smul]

/-- **Uniform-marginal characterization of pure 1-dimensional qudit codes**:
for a unit vector `ψ : (ι → ZMod d) → ℂ`, the code `span ℂ {ψ}` is pure to distance `d'` iff
every subsystem `S` of size `< d'` has maximally mixed reduced density matrix `d^{-|S|} I`. -/
theorem isQuditPure_span_singleton_iff_isUniformMarginal {ψ : (ι → ZMod d) → ℂ}
    (hnorm : star ψ ⬝ᵥ ψ = 1) {d' : ℕ} :
    QCode.IsQuditPure (Submodule.span ℂ {ψ} : QCode (ι → ZMod d)) d' ↔
      ∀ S : Finset ι, S.card < d' → IsUniformMarginal ψ S := by
  rw [isQuditPure_span_singleton_iff_braket hnorm]
  constructor
  · intro hpure S hcard
    let M : Matrix ({i // i ∈ S} → ZMod d) ({i // i ∈ S} → ZMod d) ℂ :=
      Matrix.of fun r r' =>
        ∑ c : {i // i ∉ S} → ZMod d, ψ (mergeCfg S r c) * star (ψ (mergeCfg S r' c))
    have hHerm : Mᴴ = M := by
      ext r r'
      simp only [conjTranspose_apply, M, Matrix.of_apply, star_sum, star_mul', star_star, mul_comm]
    have htr0 : M.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, M, Matrix.of_apply]
      rw [← Fintype.sum_prod_type (f := fun p : ({i // i ∈ S} → ZMod d) ×
        ({i // i ∉ S} → ZMod d) => ψ (mergeCfg S p.fst p.snd) * star (ψ (mergeCfg S p.fst p.snd)))]
      rw [← Fintype.sum_equiv (splitCfgEquiv S)
        (fun x => star (ψ x) * ψ x)
        (fun p => ψ (mergeCfg S p.fst p.snd) * star (ψ (mergeCfg S p.fst p.snd)))
        (fun x => by
          have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
            (splitCfgEquiv S).left_inv x
          rw [hx, mul_comm])]
      exact hnorm
    have htr_sigma : ∀ u : Symp {i // i ∈ S} (ZMod d), u ≠ 0 →
        ((QuditPauli.sigma u)ᴴ * M).trace = 0 := fun u hu => by
      let v : Symp ι (ZMod d) :=
        Symp.mk
          (fun i => if h : i ∈ S then Symp.x u ⟨i, h⟩ else 0)
          (fun i => if h : i ∈ S then Symp.z u ⟨i, h⟩ else 0)
      have hv_supp : Symp.support v ⊆ S := by
        intro i hi
        by_contra hiS
        rw [Symp.mem_support] at hi
        simp [v, hiS] at hi
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hu
        refine Symp.ext_xz ?_ ?_
        · funext ⟨i, hi⟩
          have := congrFun (congrArg Symp.x hv0) i
          simpa [v, hi] using this
        · funext ⟨i, hi⟩
          have := congrFun (congrArg Symp.z hv0) i
          simpa [v, hi] using this
      have hpos : 0 < Symp.weight v := by
        rw [Symp.weight, card_pos]
        by_contra hmt; rw [not_nonempty_iff_eq_empty] at hmt
        apply hv_ne
        refine Symp.ext_xz ?_ ?_ <;> funext i
        · by_contra hx
          have : i ∈ Symp.support v := Symp.mem_support.2 (Or.inl hx)
          rw [hmt] at this; exact notMem_empty i this
        · by_contra hz
          have : i ∈ Symp.support v := Symp.mem_support.2 (Or.inr hz)
          rw [hmt] at this; exact notMem_empty i this
      have hlt : Symp.weight v < d' := lt_of_le_of_lt (card_le_card hv_supp) hcard
      have hexp : star ψ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ) = 0 := hpure v hpos hlt
      have htr_eq : (QuditPauli.sigma u * M).trace = star ψ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ) := by
        rw [sigma_braket_eq, Fintype.sum_equiv (splitCfgEquiv S)
          _ (fun p => star (ψ (mergeCfg S p.fst p.snd + Symp.x v)) *
            (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mergeCfg S p.fst p.snd) *
              ψ (mergeCfg S p.fst p.snd)))
          (fun x => by
            have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
              (splitCfgEquiv S).left_inv x
            rw [hx]), Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, Matrix.of_apply]
        have happly : ∀ r r', QuditPauli.sigma u r r' =
            if r = r' + Symp.x u then QuditPauli.phaseChar d (Symp.z u ⬝ᵥ r') else 0 := fun r r' =>
          by simp [QuditPauli.sigma, QuditPauli.toMatrix_apply, GenPauli.ofSymp]
        simp_rw [happly]
        rw [sum_comm]
        refine sum_congr rfl fun r' _ => ?_
        rw [sum_eq_single (r' + Symp.x u) (fun r _ hr => by simp [hr]) (by simp)]
        simp only [↓reduceIte, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        have hadd : mergeCfg S r' c + Symp.x v = mergeCfg S (r' + Symp.x u) c := by
          funext i; simp only [Pi.add_apply, mergeCfg, v, Symp.x_mk]
          split_ifs with h <;> simp
        have hdot : Symp.z v ⬝ᵥ mergeCfg S r' c = Symp.z u ⬝ᵥ r' := by
          simp only [dotProduct, v, Symp.z_mk, mergeCfg]
          rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [hi])]
          exact sum_bij (fun i hi => ⟨i, hi⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun i _ => ⟨i.val, i.property, rfl⟩) fun i hi => by simp [hi]
        rw [hadd, hdot]; ring
      have hconj_tr :
          ((QuditPauli.sigma u)ᴴ * M).trace = star ((QuditPauli.sigma u * M).trace) := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hHerm, Matrix.trace_mul_comm]
      rw [hconj_tr, htr_eq, hexp, star_zero]
    have hM_eq : M = ((d : ℂ) ^ S.card)⁻¹ • (1 : Matrix _ _ ℂ) := by
      have hexp := QuditPauli.eq_sum_trace_smul_sigma M
      rw [sum_eq_single (0 : Symp {i // i ∈ S} (ZMod d))] at hexp
      · rw [QuditPauli.sigma_zero, conjTranspose_one, Matrix.one_mul, htr0, mul_one,
          Fintype.card_coe] at hexp
        exact hexp
      · intro u _ hu; rw [htr_sigma u hu, mul_zero, zero_smul]
      · simp
    intro r r'
    have h := congrFun (congrFun hM_eq r) r'
    simpa [M, Matrix.smul_apply, Matrix.one_apply] using h
  · intro hunif v hpos hlt
    let S := Symp.support v
    have hS : S.card < d' := by simpa [S, Symp.weight] using hlt
    have hm := hunif S hS
    rw [sigma_braket_eq, Fintype.sum_equiv (splitCfgEquiv S)
      _ (fun p => star (ψ (mergeCfg S p.fst p.snd + Symp.x v)) *
        (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mergeCfg S p.fst p.snd) *
          ψ (mergeCfg S p.fst p.snd)))
      (fun x => by
        have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
          (splitCfgEquiv S).left_inv x
        rw [hx]), Fintype.sum_prod_type]
    let xS : {i // i ∈ S} → ZMod d := fun i => Symp.x v i.val
    let zS : {i // i ∈ S} → ZMod d := fun i => Symp.z v i.val
    have hx_out : ∀ i, i ∉ S → Symp.x v i = 0 := fun i hi => by
      by_contra h; exact hi (Symp.mem_support.2 (Or.inl h))
    have hz_out : ∀ i, i ∉ S → Symp.z v i = 0 := fun i hi => by
      by_contra h; exact hi (Symp.mem_support.2 (Or.inr h))
    have hterm : ∀ r : {i // i ∈ S} → ZMod d,
        ∑ c : {i // i ∉ S} → ZMod d,
          star (ψ (mergeCfg S r c + Symp.x v)) *
            (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mergeCfg S r c) * ψ (mergeCfg S r c)) =
        QuditPauli.phaseChar d (zS ⬝ᵥ r) *
          (if r = r + xS then ((d : ℂ) ^ S.card)⁻¹ else 0) := fun r => by
      rw [← hm r (r + xS), mul_sum]
      refine sum_congr rfl fun c _ => ?_
      have hadd : mergeCfg S r c + Symp.x v = mergeCfg S (r + xS) c := by
        funext i; simp only [Pi.add_apply, mergeCfg, xS]
        split_ifs with h
        · rfl
        · rw [hx_out i h, add_zero]
      have hdot : Symp.z v ⬝ᵥ mergeCfg S r c = zS ⬝ᵥ r := by
        simp only [dotProduct, zS, mergeCfg]
        rw [← sum_subset (subset_univ S) (fun i _ hi => by rw [hz_out i hi, zero_mul])]
        exact sum_bij (fun i hi => ⟨i, hi⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.val, i.property, rfl⟩) fun i hi => by simp [hi]
      rw [hadd, hdot]; ring
    simp_rw [hterm]
    by_cases hx0 : xS = 0
    · have hz0 : zS ≠ 0 := by
        intro hz
        obtain ⟨i, hi⟩ := card_pos.1 hpos
        rw [Symp.mem_support] at hi
        rcases hi with hxi | hzi
        · exact hxi (congrFun hx0 ⟨i, Symp.mem_support.2 (Or.inl hxi)⟩)
        · exact hzi (congrFun hz ⟨i, Symp.mem_support.2 (Or.inr hzi)⟩)
      simp only [hx0, add_zero, ↓reduceIte, ← sum_mul]
      rw [sum_phaseChar_dotProduct_eq_zero hz0, zero_mul]
    · refine sum_eq_zero fun r _ => ?_
      have hne : r ≠ r + xS := fun h => hx0 (by
        funext i; have := congrFun h i
        simp only [Pi.add_apply] at this
        exact add_eq_left.1 this.symm)
      simp [hne]

/-- If `IsUniformMarginal ψ S` holds for `S = ∅` (or any nonempty family), `star ψ ⬝ᵥ ψ = 1`. -/
theorem norm_eq_one_of_isUniformMarginal {ψ : (ι → ZMod d) → ℂ} {S : Finset ι}
    (hS : IsUniformMarginal ψ S) : star ψ ⬝ᵥ ψ = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [dotProduct, Fintype.sum_equiv (splitCfgEquiv S)
    _ (fun p => ψ (mergeCfg S p.fst p.snd) * star (ψ (mergeCfg S p.fst p.snd)))
    (fun x => by
      have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
        (splitCfgEquiv S).left_inv x
      rw [hx, Pi.star_apply, mul_comm]), Fintype.sum_prod_type]
  simp only [hS _ _, ↓reduceIte, sum_const, card_univ, Fintype.card_pi, prod_const,
    Fintype.card_coe, ZMod.card, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ hd)

/-! ### Tensor-product closure of pure 1-dimensional qudit codes -/

/-- **Tensor-product closure of `AME(n, d)` and pure 1-dimensional qudit codes**:
if pure `((n, 1, δ))_{d₁}` and `((n, 1, δ))_{d₂}` codes exist on the same register `ι`, then a
pure `((n, 1, δ))_{d₁ d₂}` code exists on `ι` (with no primality or stabilizer assumption). -/
theorem exists_isQuditPure_mul {d₁ d₂ δ : ℕ} [NeZero d₁] [NeZero d₂]
    (h₁ : ∃ Q₁ : QCode (ι → ZMod d₁), finrank ℂ Q₁ = 1 ∧ Q₁.IsQuditPure δ)
    (h₂ : ∃ Q₂ : QCode (ι → ZMod d₂), finrank ℂ Q₂ = 1 ∧ Q₂.IsQuditPure δ) :
    ∃ Q : QCode (ι → ZMod (d₁ * d₂)), finrank ℂ Q = 1 ∧ Q.IsQuditPure δ := by
  have : NeZero (d₁ * d₂) := ⟨mul_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  obtain ⟨Q₁, hK₁, hP₁⟩ := h₁
  obtain ⟨Q₂, hK₂, hP₂⟩ := h₂
  have get_unit : ∀ {m : ℕ} [NeZero m] {Q : QCode (ι → ZMod m)},
      finrank ℂ Q = 1 →
      ∃ ψ : (ι → ZMod m) → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ Q = Submodule.span ℂ {ψ} := by
    intro m _ Q hK
    have hne : Q ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hK; omega
    obtain ⟨v, hvQ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hre : 0 < (star v ⬝ᵥ v).re := by
      have hsum : (star v ⬝ᵥ v).re = ∑ x, Complex.normSq (v x) := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
        exact sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hsum]
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hv0
      exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨x₀, mem_univ x₀, Complex.normSq_pos.2 hx₀⟩
    have him : (star v ⬝ᵥ v).im = 0 := by
      simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
      exact sum_eq_zero fun x _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
    have hr_pos : 0 < r := Real.sqrt_pos.2 hre
    let ψ : (ι → ZMod m) → ℂ := ((r : ℂ)⁻¹) • v
    have hnorm : star ψ ⬝ᵥ ψ = 1 := by
      have hv_eq : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := Complex.ext rfl (by simpa using him)
      have hstar : star ψ = ((r : ℂ)⁻¹) • star v := by
        funext x; simp [ψ]
      rw [hstar, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv_eq]
      have hsq : ((r : ℂ)⁻¹) * ((r : ℂ)⁻¹ * ((star v ⬝ᵥ v).re : ℂ)) =
          ((r⁻¹ * r⁻¹ * (star v ⬝ᵥ v).re : ℝ) : ℂ) := by push_cast; ring
      rw [hsq, ← mul_inv, Real.mul_self_sqrt hre.le, inv_mul_cancel₀ hre.ne', Complex.ofReal_one]
    have hψ_ne : ψ ≠ 0 := by intro h; rw [h, dotProduct_zero] at hnorm; exact zero_ne_one hnorm
    have hle : Submodule.span ℂ {ψ} ≤ Q :=
      (Submodule.span_singleton_le_iff_mem ψ Q).2 (Submodule.smul_mem Q _ hvQ)
    have heq : Submodule.span ℂ {ψ} = Q :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hψ_ne, hK])
    exact ⟨ψ, hnorm, heq.symm⟩
  obtain ⟨ψ₁, hnorm₁, rfl⟩ := get_unit hK₁
  obtain ⟨ψ₂, hnorm₂, rfl⟩ := get_unit hK₂
  rw [isQuditPure_span_singleton_iff_isUniformMarginal hnorm₁] at hP₁
  rw [isQuditPure_span_singleton_iff_isUniformMarginal hnorm₂] at hP₂
  let e : ZMod (d₁ * d₂) ≃ ZMod d₁ × ZMod d₂ :=
    Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_prod])
  let ψ : (ι → ZMod (d₁ * d₂)) → ℂ := fun x =>
    ψ₁ (fun i => (e (x i)).fst) * ψ₂ (fun i => (e (x i)).snd)
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    let ePi : (ι → ZMod (d₁ * d₂)) ≃ (ι → ZMod d₁) × (ι → ZMod d₂) :=
      { toFun := fun x => (fun i => (e (x i)).fst, fun i => (e (x i)).snd)
        invFun := fun p i => e.symm (p.fst i, p.snd i)
        left_inv := fun x => by funext i; simp
        right_inv := fun p => by ext i <;> simp }
    rw [dotProduct, Fintype.sum_equiv ePi
      _ (fun p => (star (ψ₁ p.fst) * ψ₁ p.fst) * (star (ψ₂ p.snd) * ψ₂ p.snd))
      (fun x => by simp only [ψ, ePi, Equiv.coe_fn_mk, Pi.star_apply, star_mul']; ring),
      Fintype.sum_prod_type]
    have hfac : ∑ a : ι → ZMod d₁, ∑ b : ι → ZMod d₂,
        (star (ψ₁ a) * ψ₁ a) * (star (ψ₂ b) * ψ₂ b) =
        (star ψ₁ ⬝ᵥ ψ₁) * (star ψ₂ ⬝ᵥ ψ₂) := by
      simp only [dotProduct, Pi.star_apply, sum_mul]
      exact sum_congr rfl fun a _ => (mul_sum ..).symm
    rw [hfac, hnorm₁, hnorm₂, mul_one]
  have hψ_ne : ψ ≠ 0 := by intro h; rw [h, dotProduct_zero] at hnorm; exact zero_ne_one hnorm
  refine ⟨Submodule.span ℂ {ψ}, finrank_span_singleton hψ_ne, ?_⟩
  rw [isQuditPure_span_singleton_iff_isUniformMarginal hnorm]
  intro S hS r r'
  let eC : ({i // i ∉ S} → ZMod (d₁ * d₂)) ≃
      ({i // i ∉ S} → ZMod d₁) × ({i // i ∉ S} → ZMod d₂) :=
    { toFun := fun c => (fun i => (e (c i)).fst, fun i => (e (c i)).snd)
      invFun := fun p i => e.symm (p.fst i, p.snd i)
      left_inv := fun c => by funext i; simp
      right_inv := fun p => by ext i <;> simp }
  let r₁ : {i // i ∈ S} → ZMod d₁ := fun i => (e (r i)).fst
  let r₂ : {i // i ∈ S} → ZMod d₂ := fun i => (e (r i)).snd
  let r₁' : {i // i ∈ S} → ZMod d₁ := fun i => (e (r' i)).fst
  let r₂' : {i // i ∈ S} → ZMod d₂ := fun i => (e (r' i)).snd
  rw [Fintype.sum_equiv eC
    _ (fun p => (ψ₁ (mergeCfg S r₁ p.fst) * star (ψ₁ (mergeCfg S r₁' p.fst))) *
      (ψ₂ (mergeCfg S r₂ p.snd) * star (ψ₂ (mergeCfg S r₂' p.snd))))
    (fun c => by
      have hm1 : (fun i => (e (mergeCfg S r c i)).fst) = mergeCfg S r₁ (eC c).fst := by
        funext i; simp only [mergeCfg, r₁, eC, Equiv.coe_fn_mk]; split_ifs <;> rfl
      have hm2 : (fun i => (e (mergeCfg S r c i)).snd) = mergeCfg S r₂ (eC c).snd := by
        funext i; simp only [mergeCfg, r₂, eC, Equiv.coe_fn_mk]; split_ifs <;> rfl
      have hm1' : (fun i => (e (mergeCfg S r' c i)).fst) = mergeCfg S r₁' (eC c).fst := by
        funext i; simp only [mergeCfg, r₁', eC, Equiv.coe_fn_mk]; split_ifs <;> rfl
      have hm2' : (fun i => (e (mergeCfg S r' c i)).snd) = mergeCfg S r₂' (eC c).snd := by
        funext i; simp only [mergeCfg, r₂', eC, Equiv.coe_fn_mk]; split_ifs <;> rfl
      simp only [ψ, hm1, hm2, hm1', hm2', star_mul']; ring),
    Fintype.sum_prod_type]
  have hfac : ∑ c₁ : {i // i ∉ S} → ZMod d₁, ∑ c₂ : {i // i ∉ S} → ZMod d₂,
      (ψ₁ (mergeCfg S r₁ c₁) * star (ψ₁ (mergeCfg S r₁' c₁))) *
        (ψ₂ (mergeCfg S r₂ c₂) * star (ψ₂ (mergeCfg S r₂' c₂))) =
      (∑ c₁, ψ₁ (mergeCfg S r₁ c₁) * star (ψ₁ (mergeCfg S r₁' c₁))) *
        (∑ c₂, ψ₂ (mergeCfg S r₂ c₂) * star (ψ₂ (mergeCfg S r₂' c₂))) := by
    rw [sum_mul]; refine sum_congr rfl fun c₁ _ => (mul_sum ..).symm
  rw [hfac, hP₁ S hS r₁ r₁', hP₂ S hS r₂ r₂']
  have hiff : r = r' ↔ r₁ = r₁' ∧ r₂ = r₂' := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      apply e.injective
      exact Prod.ext (congrFun h1 i) (congrFun h2 i)
  by_cases hrr : r = r'
  · obtain ⟨h1, h2⟩ := hiff.1 hrr
    simp only [hrr, h1, h2, ↓reduceIte, Nat.cast_mul, mul_pow, mul_inv]
  · simp only [hrr, ↓reduceIte]
    by_cases h1 : r₁ = r₁'
    · have h2 : r₂ ≠ r₂' := fun h2 => hrr (hiff.2 ⟨h1, h2⟩)
      simp [h2]
    · simp [h1]

end UniformMarginal

/-! ### Three-bipartition criterion for `AME(4, d)` -/

section Bipartitions

variable {d : ℕ} [NeZero d]

/-- Complement symmetry of uniform marginals on a balanced bipartition (`|S| = |Sᶜ|`). -/
private theorem isUniformMarginal_compl_of_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → ZMod d) → ℂ} {S : Finset ι} (hcard : S.card = Sᶜ.card)
    (hS : IsUniformMarginal ψ S) : IsUniformMarginal ψ Sᶜ := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  let e : {i // i ∈ S} ≃ {i // i ∉ S} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe, ← Finset.card_compl,
        hcard])
  let ePi : ({i // i ∈ S} → ZMod d) ≃ ({i // i ∉ S} → ZMod d) :=
    Equiv.arrowCongr e (Equiv.refl (ZMod d))
  let M : Matrix ({i // i ∈ S} → ZMod d) ({i // i ∈ S} → ZMod d) ℂ :=
    Matrix.of fun r r' => ψ (mergeCfg S r (ePi r'))
  let B : Matrix ({i // i ∈ S} → ZMod d) ({i // i ∈ S} → ZMod d) ℂ :=
    ((d : ℂ) ^ S.card) • Mᴴ
  have hMB : M * B = 1 := by
    rw [show M * B = ((d : ℂ) ^ S.card) • (M * Mᴴ) from Matrix.mul_smul ..]
    ext r r'
    simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
      M, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
    have hsum : ∑ c : {i // i ∈ S} → ZMod d,
        ψ (mergeCfg S r (ePi c)) * star (ψ (mergeCfg S r' (ePi c))) =
        if r = r' then ((d : ℂ) ^ S.card)⁻¹ else 0 := by
      rw [Fintype.sum_equiv ePi
        (fun c => ψ (mergeCfg S r (ePi c)) * star (ψ (mergeCfg S r' (ePi c))))
        (fun c => ψ (mergeCfg S r c) * star (ψ (mergeCfg S r' c))) (fun _ => rfl)]
      exact hS r r'
    rw [hsum]
    split_ifs <;> simp [mul_inv_cancel₀ (pow_ne_zero _ hd)]
  have hBM : B * M = 1 := mul_eq_one_comm.1 hMB
  intro c c'
  let e1 : {i // i ∈ Sᶜ} ≃ {i // i ∉ S} := Equiv.subtypeEquivRight fun i => mem_compl
  let e2 : {i // i ∉ Sᶜ} ≃ {i // i ∈ S} := Equiv.subtypeEquivRight fun i => by simp
  let u : {i // i ∈ S} → ZMod d := ePi.symm (c ∘ e1.symm)
  let u' : {i // i ∈ S} → ZMod d := ePi.symm (c' ∘ e1.symm)
  have hBM' : ((d : ℂ) ^ S.card) • (Mᴴ * M) = 1 := by
    rwa [← Matrix.smul_mul]
  have hBM_entry := congrFun (congrFun hBM' u') u
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
    M, Matrix.of_apply, smul_eq_mul, Matrix.one_apply] at hBM_entry
  have hdiv : ∑ r : {i // i ∈ S} → ZMod d,
      star (ψ (mergeCfg S r (ePi u'))) * ψ (mergeCfg S r (ePi u)) =
      if u' = u then ((d : ℂ) ^ S.card)⁻¹ else 0 := by
    have hpow : (d : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ hd
    by_cases hu : u' = u
    · simp only [hu, ↓reduceIte] at hBM_entry ⊢
      exact mul_left_cancel₀ hpow (by rw [hBM_entry, mul_inv_cancel₀ hpow])
    · simp only [hu, ↓reduceIte] at hBM_entry ⊢
      exact (mul_eq_zero.1 hBM_entry).resolve_left hpow
  have hsum_eq : ∑ r : {i // i ∉ Sᶜ} → ZMod d,
      ψ (mergeCfg Sᶜ c r) * star (ψ (mergeCfg Sᶜ c' r)) =
      ∑ r : {i // i ∈ S} → ZMod d,
        star (ψ (mergeCfg S r (ePi u'))) * ψ (mergeCfg S r (ePi u)) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr e2 (Equiv.refl (ZMod d))) _ _ fun r => ?_
    have h1 : mergeCfg Sᶜ c r = mergeCfg S (fun i => r (e2.symm i)) (ePi u) := by
      funext i; simp only [mergeCfg, u, ePi.apply_symm_apply]
      by_cases hi : i ∈ S
      · have hic : i ∉ Sᶜ := by simp [hi]
        simp only [hi, hic, ↓reduceDIte]; rfl
      · have hic : i ∈ Sᶜ := mem_compl.2 hi
        simp only [hi, hic, ↓reduceDIte]; rfl
    have h2 : mergeCfg Sᶜ c' r = mergeCfg S (fun i => r (e2.symm i)) (ePi u') := by
      funext i; simp only [mergeCfg, u', ePi.apply_symm_apply]
      by_cases hi : i ∈ S
      · have hic : i ∉ Sᶜ := by simp [hi]
        simp only [hi, hic, ↓reduceDIte]; rfl
      · have hic : i ∈ Sᶜ := mem_compl.2 hi
        simp only [hi, hic, ↓reduceDIte]; rfl
    change ψ (mergeCfg Sᶜ c r) * star (ψ (mergeCfg Sᶜ c' r)) =
      star (ψ (mergeCfg S (fun i => r (e2.symm i)) (ePi u'))) *
        ψ (mergeCfg S (fun i => r (e2.symm i)) (ePi u))
    rw [h1, h2, mul_comm]
  rw [hsum_eq, hdiv, ← hcard]
  have hiff : u' = u ↔ c = c' := by
    constructor
    · intro h
      have h' : c' ∘ e1.symm = c ∘ e1.symm := by
        simpa [u, u'] using congrArg ePi h
      funext j
      have := congrFun h' (e1 j)
      simpa using this.symm
    · rintro rfl; rfl
  simp only [hiff]

/-- Uniformity of a marginal descends to any subset `S ⊆ T`. -/
theorem isUniformMarginal_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → ZMod d) → ℂ} {S T : Finset ι} (hsub : S ⊆ T)
    (hT : IsUniformMarginal ψ T) : IsUniformMarginal ψ S := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  let eCompl : ({i // i ∉ S} → ZMod d) ≃
      ({i // i ∈ T \ S} → ZMod d) × ({i // i ∉ T} → ZMod d) :=
    { toFun := fun c =>
        (fun i => c ⟨i.val, (mem_sdiff.1 i.property).2⟩,
         fun i => c ⟨i.val, fun h => i.property (hsub h)⟩)
      invFun := fun p i =>
        if h : i.val ∈ T then p.fst ⟨i.val, mem_sdiff.2 ⟨h, i.property⟩⟩
        else p.snd ⟨i.val, h⟩
      left_inv := fun c => by funext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
      right_inv := fun p => by
        ext ⟨i, hi⟩
        · simp [(mem_sdiff.1 hi).1]
        · simp [hi] }
  let extT : ({i // i ∈ S} → ZMod d) → ({i // i ∈ T \ S} → ZMod d) → ({i // i ∈ T} → ZMod d) :=
    fun r m i => if h : i.val ∈ S then r ⟨i.val, h⟩
      else m ⟨i.val, mem_sdiff.2 ⟨i.property, h⟩⟩
  intro r r'
  rw [Fintype.sum_equiv eCompl
    _ (fun p => ψ (mergeCfg T (extT r p.fst) p.snd) * star (ψ (mergeCfg T (extT r' p.fst) p.snd)))
    (fun c => by
      have hm : ∀ (w : {i // i ∈ S} → ZMod d),
          mergeCfg S w c = mergeCfg T (extT w (eCompl c).fst) (eCompl c).snd := fun w => by
        funext i; simp only [mergeCfg, extT, eCompl, Equiv.coe_fn_mk]
        by_cases hiS : i ∈ S
        · simp [hiS, hsub hiS]
        · by_cases hiT : i ∈ T <;> simp [hiS, hiT]
      rw [hm r, hm r']), Fintype.sum_prod_type]
  simp_rw [hT (extT r _) (extT r' _)]
  have hiff : ∀ m : {i // i ∈ T \ S} → ZMod d, extT r m = extT r' m ↔ r = r' := fun m => by
    constructor
    · intro h; funext ⟨i, hi⟩
      have := congrFun h ⟨i, hsub hi⟩
      simpa [extT, hi] using this
    · rintro rfl; rfl
  simp_rw [hiff]
  by_cases hrr : r = r'
  · simp only [hrr, ↓reduceIte, sum_const, card_univ, Fintype.card_pi, prod_const,
      Fintype.card_coe, ZMod.card, nsmul_eq_mul]
    push_cast
    have hcard : (T \ S).card + S.card = T.card := card_sdiff_add_card_eq_card hsub
    rw [← hcard, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd), one_mul]
  · simp [hrr]

/-- Three-bipartition criterion for `AME(4, d)`: if a 4-qudit vector `ψ : (Fin 4 → ZMod d) → ℂ`
has maximally mixed `d⁻² I` marginals on `12|34`, `13|24`, and `14|23`, then `span ℂ {ψ}` is an
`AME(4, d)` state (`finrank = 1`, `IsQuditPure 3`). -/
theorem exists_ame_four_of_bipartitions (ψ : (Fin 4 → ZMod d) → ℂ)
    (h12 : ∀ a b a' b' : ZMod d,
      ∑ c : ZMod d, ∑ e : ZMod d, ψ ![a, b, c, e] * star (ψ ![a', b', c, e]) =
        if a = a' ∧ b = b' then ((d : ℂ) ^ 2)⁻¹ else 0)
    (h13 : ∀ a c a' c' : ZMod d,
      ∑ b : ZMod d, ∑ e : ZMod d, ψ ![a, b, c, e] * star (ψ ![a', b, c', e]) =
        if a = a' ∧ c = c' then ((d : ℂ) ^ 2)⁻¹ else 0)
    (h14 : ∀ a e a' e' : ZMod d,
      ∑ b : ZMod d, ∑ c : ZMod d, ψ ![a, b, c, e] * star (ψ ![a', b, c, e']) =
        if a = a' ∧ e = e' then ((d : ℂ) ^ 2)⁻¹ else 0) :
    ∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  have mkPair : ∀ {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
      (hdisj : ∀ x : Fin 4, x = i ∨ x = j ∨ x = k ∨ x = l)
      (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l),
      IsUniformMarginal ψ ({i, j} : Finset (Fin 4)) ↔
      ∀ (a b a' b' : ZMod d),
        ∑ c : ZMod d, ∑ e : ZMod d,
          ψ (fun x => if x = i then a else if x = j then b else if x = k then c else e) *
          star (ψ (fun x => if x = i then a' else if x = j then b' else if x = k then c else e)) =
          if a = a' ∧ b = b' then ((d : ℂ) ^ 2)⁻¹ else 0 := by
    intro i j k l hij hkl hdisj hik hil hjk hjl
    let S : Finset (Fin 4) := {i, j}
    have hcardS : S.card = 2 := card_pair hij
    let eR : ({x // x ∈ S} → ZMod d) ≃ ZMod d × ZMod d :=
      { toFun := fun r => (r ⟨i, by simp [S]⟩, r ⟨j, by simp [S]⟩)
        invFun := fun p x => if x.val = i then p.fst else p.snd
        left_inv := fun r => by
          funext ⟨x, hx⟩
          simp only [S, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [hij.symm]
        right_inv := fun p => by ext <;> simp [hij.symm] }
    let eC : ({x // x ∉ S} → ZMod d) ≃ ZMod d × ZMod d :=
      { toFun := fun c => (c ⟨k, by simp [S, hik.symm, hjk.symm]⟩,
                           c ⟨l, by simp [S, hil.symm, hjl.symm]⟩)
        invFun := fun p x => if x.val = k then p.fst else p.snd
        left_inv := fun c => by
          funext ⟨x, hx⟩
          rcases hdisj x with rfl | rfl | rfl | rfl
          · exact absurd (by simp [S]) hx
          · exact absurd (by simp [S]) hx
          · simp
          · simp [hkl.symm]
        right_inv := fun p => by ext <;> simp [hkl.symm] }
    have hmerge : ∀ (r : {x // x ∈ S} → ZMod d) (c : {x // x ∉ S} → ZMod d),
        mergeCfg S r c = fun x =>
          if x = i then (eR r).fst else if x = j then (eR r).snd
          else if x = k then (eC c).fst else (eC c).snd := fun r c => by
      funext x
      rcases hdisj x with rfl | rfl | rfl | rfl
      · simp [mergeCfg, S, eR]
      · simp [mergeCfg, S, eR, hij.symm]
      · simp [mergeCfg, S, eC, hik.symm, hjk.symm]
      · simp [mergeCfg, S, eC, hil.symm, hjl.symm, hkl.symm]
    constructor
    · intro h a b a' b'
      have h1 := h (eR.symm (a, b)) (eR.symm (a', b'))
      rw [Fintype.sum_equiv eC _ (fun p =>
        ψ (fun x => if x = i then a else if x = j then b else if x = k then p.fst else p.snd) *
        star (ψ (fun x =>
          if x = i then a' else if x = j then b' else if x = k then p.fst else p.snd)))
        (fun c => by rw [hmerge, hmerge, eR.apply_symm_apply, eR.apply_symm_apply]),
        Fintype.sum_prod_type] at h1
      rw [h1, hcardS]
      have hiff : eR.symm (a, b) = eR.symm (a', b') ↔ a = a' ∧ b = b' := by
        rw [eR.symm.injective.eq_iff, Prod.mk.injEq]
      simp only [hiff]
    · intro h r r'
      rw [Fintype.sum_equiv eC _ (fun p =>
        ψ (fun x => if x = i then (eR r).fst else if x = j then (eR r).snd
          else if x = k then p.fst else p.snd) *
        star (ψ (fun x => if x = i then (eR r').fst else if x = j then (eR r').snd
          else if x = k then p.fst else p.snd)))
        (fun c => by rw [hmerge, hmerge]), Fintype.sum_prod_type, h, hcardS]
      have hiff : ((eR r).fst = (eR r').fst ∧ (eR r).snd = (eR r').snd) ↔ r = r' := by
        rw [← Prod.ext_iff, eR.injective.eq_iff]
      simp only [hiff]
  have hU12 : IsUniformMarginal ψ ({0, 1} : Finset (Fin 4)) := by
    rw [mkPair (by decide : (0 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)
      (fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)]
    intro a b a' b'
    refine (sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_).trans (h12 a b a' b')
    have hA : (fun x : Fin 4 =>
        if x = 0 then a else if x = 1 then b else if x = 2 then c else e) =
        ![a, b, c, e] := by funext x; fin_cases x <;> rfl
    have hB : (fun x : Fin 4 =>
        if x = 0 then a' else if x = 1 then b' else if x = 2 then c else e) =
        ![a', b', c, e] := by funext x; fin_cases x <;> rfl
    rw [hA, hB]
  have hU13 : IsUniformMarginal ψ ({0, 2} : Finset (Fin 4)) := by
    rw [mkPair (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)
      (fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)]
    intro a c a' c'
    refine (sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_).trans (h13 a c a' c')
    have hA : (fun x : Fin 4 =>
        if x = 0 then a else if x = 2 then c else if x = 1 then b else e) =
        ![a, b, c, e] := by funext x; fin_cases x <;> rfl
    have hB : (fun x : Fin 4 =>
        if x = 0 then a' else if x = 2 then c' else if x = 1 then b else e) =
        ![a', b, c', e] := by funext x; fin_cases x <;> rfl
    rw [hA, hB]
  have hU14 : IsUniformMarginal ψ ({0, 3} : Finset (Fin 4)) := by
    rw [mkPair (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 2)
      (fun x => by fin_cases x <;> simp) (by decide) (by decide) (by decide) (by decide)]
    intro a e a' e'
    refine (sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_).trans (h14 a e a' e')
    have hA : (fun x : Fin 4 =>
        if x = 0 then a else if x = 3 then e else if x = 1 then b else c) =
        ![a, b, c, e] := by funext x; fin_cases x <;> rfl
    have hB : (fun x : Fin 4 =>
        if x = 0 then a' else if x = 3 then e' else if x = 1 then b else c) =
        ![a', b, c, e'] := by funext x; fin_cases x <;> rfl
    rw [hA, hB]
  have hU34 : IsUniformMarginal ψ ({2, 3} : Finset (Fin 4)) := by
    have heq : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
    rw [← heq]
    exact isUniformMarginal_compl_of_card_eq (by decide) hU12
  have hU24 : IsUniformMarginal ψ ({1, 3} : Finset (Fin 4)) := by
    have heq : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
    rw [← heq]
    exact isUniformMarginal_compl_of_card_eq (by decide) hU13
  have hU23 : IsUniformMarginal ψ ({1, 2} : Finset (Fin 4)) := by
    have heq : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
    rw [← heq]
    exact isUniformMarginal_compl_of_card_eq (by decide) hU14
  have hnorm : star ψ ⬝ᵥ ψ = 1 := norm_eq_one_of_isUniformMarginal hU12
  have hψ_ne : ψ ≠ 0 := by intro h; rw [h, dotProduct_zero] at hnorm; exact zero_ne_one hnorm
  refine ⟨Submodule.span ℂ {ψ}, finrank_span_singleton hψ_ne, ?_⟩
  rw [isQuditPure_span_singleton_iff_isUniformMarginal hnorm]
  intro S hS
  have hsub_pair : ∃ T ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3},
      {2, 3}, {1, 3}, {1, 2}} : Finset (Finset (Fin 4))), S ⊆ T := by
    revert S hS
    decide +kernel
  obtain ⟨T, hTmem, hST⟩ := hsub_pair
  simp only [mem_insert, mem_singleton] at hTmem
  rcases hTmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isUniformMarginal_of_subset hST hU12
  · exact isUniformMarginal_of_subset hST hU13
  · exact isUniformMarginal_of_subset hST hU14
  · exact isUniformMarginal_of_subset hST hU34
  · exact isUniformMarginal_of_subset hST hU24
  · exact isUniformMarginal_of_subset hST hU23

end Bipartitions

/-! ### Explicit `AME(4, q)` for every prime power `q ≥ 3` -/

section PrimePowerAMEFour

/-- **Explicit `AME(4, q)` state for every prime power `q = p^k ≥ 3`**, given by the linear MDS
state `|ψ⟩ = q⁻¹ ∑_{a, b ∈ F_q} |a, b, a + b, a + α b⟩` for any `α ∈ F_q \ {0, 1}`. -/
theorem exists_ame_four_of_primePow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (h3 : 3 ≤ p ^ k)
    [NeZero (p ^ k)] :
    ∃ Q : QCode (Fin 4 → ZMod (p ^ k)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  have hcardF_nat : Nat.card F = p ^ k := GaloisField.card p k hk.ne'
  have hfinF : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardF_nat]; exact NeZero.ne _)
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ k := by rwa [← Nat.card_eq_fintype_card]
  let e : ZMod (p ^ k) ≃ F := Fintype.equivOfCardEq (by rw [ZMod.card, hcardF])
  have hα_ex : ∃ α : F, α ≠ 0 ∧ α ≠ 1 := by
    have hgt : ({(0 : F), 1} : Finset F).card < (univ : Finset F).card := by
      have hle : ({(0 : F), 1} : Finset F).card ≤ 2 := card_le_two
      rw [card_univ, hcardF]; omega
    obtain ⟨α, _, hα⟩ := exists_mem_notMem_of_card_lt_card hgt
    simp only [mem_insert, mem_singleton, not_or] at hα
    exact ⟨α, hα.1, hα.2⟩
  obtain ⟨α, hα0, hα1⟩ := hα_ex
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.2 hα1
  let ψ : (Fin 4 → ZMod (p ^ k)) → ℂ := fun x =>
    if e (x 2) = e (x 0) + e (x 1) ∧ e (x 3) = e (x 0) + α * e (x 1)
    then ((p ^ k : ℕ) : ℂ)⁻¹ else 0
  refine exists_ame_four_of_bipartitions ψ ?_ ?_ ?_
  · intro a b a' b'
    rw [sum_eq_single (e.symm (e a + e b))]
    · rw [sum_eq_single (e.symm (e a + α * e b))]
      · by_cases h : a = a' ∧ b = b'
        · rcases h with ⟨rfl, rfl⟩
          simp [ψ, sq]
        · have hnot : ¬(e a + e b = e a' + e b' ∧ e a + α * e b = e a' + α * e b') := by
            rintro ⟨h1, h2⟩
            have hb : α * (e b - e b') = e b - e b' := by linear_combination h2 - h1
            have hb0 : (α - 1) * (e b - e b') = 0 := by linear_combination hb
            have hbe : e b = e b' := sub_eq_zero.1 ((mul_eq_zero.1 hb0).resolve_left hα1')
            have hae : e a = e a' := by linear_combination h1 - hbe
            exact h ⟨e.injective hae, e.injective hbe⟩
          simp [ψ, h, hnot]
      · intro u _ hu
        have hne : e u ≠ e a + α * e b := fun h => hu (e.injective (by simpa using h))
        simp [ψ, hne]
      · simp
    · intro c _ hc
      refine sum_eq_zero fun u _ => ?_
      have hne : e c ≠ e a + e b := fun h => hc (e.injective (by simpa using h))
      simp [ψ, hne]
    · simp
  · intro a c a' c'
    rw [sum_eq_single (e.symm (e c - e a))]
    · rw [sum_eq_single (e.symm (e a + α * (e c - e a)))]
      · by_cases h : a = a' ∧ c = c'
        · rcases h with ⟨rfl, rfl⟩
          simp [ψ, sq]
        · have hnot : ¬(e c' = e a' + (e c - e a) ∧ a = a') := by
            rintro ⟨h1, rfl⟩
            exact h ⟨rfl, e.injective (by linear_combination -h1)⟩
          simp [ψ, h, hnot]
      · intro u _ hu
        have hne : e u ≠ e a + α * (e c - e a) := fun h => hu (e.injective (by simpa using h))
        simp [ψ, hne]
      · simp
    · intro b _ hb
      refine sum_eq_zero fun u _ => ?_
      have hne : e c ≠ e a + e b := fun h => hb (e.injective (by
        rw [e.apply_symm_apply]; linear_combination -h))
      simp [ψ, hne]
    · simp
  · intro a u a' u'
    rw [sum_eq_single (e.symm (α⁻¹ * (e u - e a)))]
    · rw [sum_eq_single (e.symm (e a + α⁻¹ * (e u - e a)))]
      · have hmul : e a + α * (α⁻¹ * (e u - e a)) = e u := by
          rw [← mul_assoc, mul_inv_cancel₀ hα0, one_mul]; ring
        by_cases h : a = a' ∧ u = u'
        · rcases h with ⟨rfl, rfl⟩
          simp [ψ, hmul, sq]
        · have hnot : ¬(a = a' ∧ e u' = e a' + α * (α⁻¹ * (e u - e a))) := by
            rintro ⟨rfl, h2⟩
            exact h ⟨rfl, e.injective (by rw [← hmul, h2])⟩
          simp [ψ, h, hmul, hnot]
      · intro c _ hc
        have hne : e c ≠ e a + α⁻¹ * (e u - e a) := fun h => hc (e.injective (by simpa using h))
        simp [ψ, hne]
      · simp
    · intro b _ hb
      refine sum_eq_zero fun c _ => ?_
      have hne : e u ≠ e a + α * e b := fun h => hb (e.injective (by
        rw [e.apply_symm_apply, h, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]))
      simp [ψ, hne]
    · simp

end PrimePowerAMEFour

/-! ### Real `AME(4, 6)` state (Euler's 36 entangled officers, Pandya arXiv:2610.16673) -/

section RealAMEFourSix

/-- Exact arithmetic in `ℤ[√2]`, represented as `(p, q) : ℤ × ℤ` denoting `p + q √2`. -/
private def z2Add (x y : ℤ × ℤ) : ℤ × ℤ := (x.fst + y.fst, x.snd + y.snd)

private def z2Mul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.fst * y.fst + 2 * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst)

private def z2Sum : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | x :: xs => z2Add x (z2Sum xs)

private noncomputable def z2ToComplex (x : ℤ × ℤ) : ℂ :=
  (x.fst : ℂ) + (x.snd : ℂ) * (Real.sqrt 2 : ℂ)

private theorem z2ToComplex_zero : z2ToComplex (0, 0) = 0 := by simp [z2ToComplex]

private theorem z2ToComplex_add (x y : ℤ × ℤ) :
    z2ToComplex (z2Add x y) = z2ToComplex x + z2ToComplex y := by
  simp only [z2ToComplex, z2Add, Int.cast_add]; ring

private theorem z2ToComplex_mul_star (x y : ℤ × ℤ) :
    z2ToComplex (z2Mul x y) = z2ToComplex x * star (z2ToComplex y) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [z2ToComplex, z2Mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    star_add, star_mul', Complex.star_def, Complex.conj_ofReal, map_intCast]
  linear_combination -(x.snd : ℂ) * (y.snd : ℂ) * hsq

private theorem z2ToComplex_z2Sum (l : List (ℤ × ℤ)) :
    z2ToComplex (z2Sum l) = (l.map z2ToComplex).sum := by
  induction l with
  | nil => simp [z2Sum, z2ToComplex_zero]
  | cons x xs ih => simp [z2Sum, z2ToComplex_add, ih]

/-- Unnormalized `ℤ[√2]` amplitudes of the real 60-term `AME(4, 6)` state `√72 |ψ⟩` from
Pandya (arXiv:2610.16673, Table 1): `(0, 1)` denotes `√2` (12 classical officers) and `(±1, 0)`
denotes `±1` (48 entangled terms). -/
private def ame46Coeff (a b c e : Fin 6) : ℤ × ℤ :=
  let c2 (c1 e1 s1 c2 e2 s2 : ℤ) : ℤ × ℤ :=
    if (c.val : ℤ) = c1 ∧ (e.val : ℤ) = e1 then (s1, 0)
    else if (c.val : ℤ) = c2 ∧ (e.val : ℤ) = e2 then (s2, 0) else (0, 0)
  let c1 (c0 e0 : ℕ) : ℤ × ℤ := if c.val = c0 ∧ e.val = e0 then (0, 1) else (0, 0)
  match a.val, b.val with
  | 0, 0 => c2 1 2 (-1) 2 1 1
  | 0, 1 => c2 0 2 (-1) 2 0 1
  | 0, 2 => c2 0 1 (-1) 1 0 1
  | 0, 3 => c1 4 4
  | 0, 4 => c1 5 5
  | 0, 5 => c1 3 3
  | 1, 0 => c2 0 1 (-1) 1 0 (-1)
  | 1, 1 => c2 0 0 1 5 4 1
  | 1, 2 => c2 3 5 1 4 3 1
  | 1, 3 => c2 1 5 (-1) 3 2 (-1)
  | 1, 4 => c2 2 3 (-1) 4 1 1
  | 1, 5 => c2 2 4 (-1) 5 2 1
  | 2, 0 => c2 0 2 1 2 0 1
  | 2, 1 => c2 3 5 (-1) 4 3 1
  | 2, 2 => c2 0 0 1 5 4 (-1)
  | 2, 3 => c2 2 5 (-1) 3 1 1
  | 2, 4 => c2 1 3 (-1) 4 2 1
  | 2, 5 => c2 1 4 1 5 1 1
  | 3, 0 => c1 3 4
  | 3, 1 => c2 2 3 (-1) 4 1 (-1)
  | 3, 2 => c2 1 3 1 4 2 1
  | 3, 3 => c1 5 0
  | 3, 4 => c2 1 1 (-1) 2 2 1
  | 3, 5 => c1 0 5
  | 4, 0 => c1 5 3
  | 4, 1 => c2 1 5 1 3 2 (-1)
  | 4, 2 => c2 2 5 1 3 1 1
  | 4, 3 => c2 1 1 1 2 2 1
  | 4, 4 => c1 0 4
  | 4, 5 => c1 4 0
  | 5, 0 => c1 4 5
  | 5, 1 => c2 1 4 (-1) 5 1 1
  | 5, 2 => c2 2 4 1 5 2 1
  | 5, 3 => c1 0 3
  | 5, 4 => c1 3 0
  | 5, 5 => c2 1 2 1 2 1 1
  | _, _ => (0, 0)

/-- Nonzero entries of row `(r0, r1)` of a reshaped `36 × 36` `ℤ[√2]` table `f`. -/
private def nonzeroRow6 (f : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℤ × ℤ) (r0 r1 : Fin 6) :
    List (Fin 6 × Fin 6 × ℤ × ℤ) :=
  ((List.finRange 6).flatMap fun c0 =>
    (List.finRange 6).map fun c1 => (c0, c1, f r0 r1 c0 c1)).filter
    fun t => decide (t.snd.snd ≠ (0, 0))

/-- Sparse inner-product checker for a `36 × 36` `ℤ[√2]` reshaping `f`. -/
private def checkOrth6 (f : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℤ × ℤ) : Bool :=
  (List.finRange 6).all fun r0 =>
  (List.finRange 6).all fun r1 =>
    let row := nonzeroRow6 f r0 r1
    (List.finRange 6).all fun s0 =>
    (List.finRange 6).all fun s1 =>
      let acc := z2Sum (row.map fun t => z2Mul t.snd.snd (f s0 s1 t.fst t.snd.fst))
      acc == if r0 = s0 ∧ r1 = s1 then (2, 0) else (0, 0)

private theorem checkOrth6_sound (f : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℤ × ℤ)
    (hok : checkOrth6 f = true) (r0 r1 s0 s1 : Fin 6) :
    ∑ c0 : Fin 6, ∑ c1 : Fin 6,
      z2ToComplex (f r0 r1 c0 c1) * star (z2ToComplex (f s0 s1 c0 c1)) =
      if r0 = s0 ∧ r1 = s1 then (2 : ℂ) else 0 := by
  simp only [checkOrth6, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hok
  have heq := hok r0 r1 s0 s1
  have hsum_list : z2Sum ((nonzeroRow6 f r0 r1).map fun t =>
        z2Mul t.snd.snd (f s0 s1 t.fst t.snd.fst)) =
      z2Sum (((List.finRange 6).flatMap fun c0 =>
        (List.finRange 6).map fun c1 => z2Mul (f r0 r1 c0 c1) (f s0 s1 c0 c1))) := by
    let g : Fin 6 × Fin 6 × ℤ × ℤ → ℤ × ℤ := fun t => z2Mul t.snd.snd (f s0 s1 t.fst t.snd.fst)
    have hmap : ∀ l : List (Fin 6 × Fin 6 × ℤ × ℤ),
        z2Sum ((l.filter fun t => decide (t.snd.snd ≠ (0, 0))).map g) = z2Sum (l.map g) := by
      intro l
      induction l with
      | nil => rfl
      | cons t ts ih =>
        rw [List.filter_cons]
        by_cases ht : t.snd.snd = (0, 0)
        · have hdec : decide (t.snd.snd ≠ (0, 0)) = false := by simp [ht]
          simp only [hdec, Bool.false_eq_true, ↓reduceIte, ih, List.map_cons, z2Sum]
          have hg0 : g t = (0, 0) := by simp [g, ht, z2Mul]
          rw [hg0]; simp [z2Add]
        · have hdec : decide (t.snd.snd ≠ (0, 0)) = true := by simp [ht]
          simp only [hdec, ↓reduceIte, List.map_cons, z2Sum, ih]
    rw [nonzeroRow6, hmap, List.map_flatMap]
    congr 1
  rw [hsum_list] at heq
  have htoC := congrArg z2ToComplex heq
  rw [z2ToComplex_z2Sum, List.map_flatMap] at htoC
  have hflat : ((List.finRange 6).flatMap fun c0 =>
        ((List.finRange 6).map fun c1 => z2Mul (f r0 r1 c0 c1) (f s0 s1 c0 c1)).map
          z2ToComplex).sum =
      ∑ c0 : Fin 6, ∑ c1 : Fin 6,
        z2ToComplex (f r0 r1 c0 c1) * star (z2ToComplex (f s0 s1 c0 c1)) := by
    have hsum_fin : ∀ (h : Fin 6 → ℂ), ((List.finRange 6).map h).sum = ∑ i : Fin 6, h i :=
      fun h => by rw [← Fin.sum_univ_def]
    have hflat_sum : ∀ (l : List (Fin 6)) (k : Fin 6 → List ℂ),
        (l.flatMap k).sum = (l.map fun a => (k a).sum).sum := by
      intro l k
      induction l with
      | nil => simp
      | cons a as ih => simp [List.sum_append, ih]
    rw [hflat_sum (List.finRange 6), hsum_fin]
    refine sum_congr rfl fun c0 _ => ?_
    rw [List.map_map, hsum_fin]
    refine sum_congr rfl fun c1 _ => z2ToComplex_mul_star _ _
  rw [hflat] at htoC
  rw [htoC]
  split_ifs <;> simp [z2ToComplex]

private theorem ame46_orth12 : checkOrth6 ame46Coeff = true := by decide +kernel

private theorem ame46_orth13 :
    checkOrth6 (fun a c b e => ame46Coeff a b c e) = true := by decide +kernel

private theorem ame46_orth14 :
    checkOrth6 (fun a e b c => ame46Coeff a b c e) = true := by decide +kernel

/-- **Existence of a real `AME(4, 6)` state (Euler's 36 entangled officers)**
(Pandya, arXiv:2610.16673, Table 1 & Proposition 1; Rather–Burchardt–Bruzda–Rajchel-Mieldzioć–
Lakshminarayan–Życzkowski, Phys. Rev. Lett. 128, 080507 (2022), arXiv:2104.05122). -/
theorem exists_ame_four_six :
    ∃ Q : QCode (Fin 4 → ZMod 6), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  let ψ : (Fin 4 → ZMod 6) → ℂ := fun x =>
    ((Real.sqrt 72 : ℝ) : ℂ)⁻¹ *
      z2ToComplex (ame46Coeff (x 0) (x 1) (x 2) (x 3))
  have hscale : (((Real.sqrt 72 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 72 : ℝ) : ℂ)⁻¹) =
      (72 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  have htwo : (72 : ℂ)⁻¹ * 2 = ((6 : ℂ) ^ 2)⁻¹ := by norm_num
  refine exists_ame_four_of_bipartitions ψ ?_ ?_ ?_
  · intro a b a' b'
    have h := checkOrth6_sound ame46Coeff ame46_orth12 a b a' b'
    have hsum : ∑ c : ZMod 6, ∑ e : ZMod 6, ψ ![a, b, c, e] * star (ψ ![a', b', c, e]) =
        (72 : ℂ)⁻¹ * ∑ c : Fin 6, ∑ e : Fin 6,
          z2ToComplex (ame46Coeff a b c e) * star (z2ToComplex (ame46Coeff a' b' c e)) := by
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_mul']
      calc ((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * z2ToComplex (ame46Coeff a b c e) *
              (star ((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * star (z2ToComplex (ame46Coeff a' b' c e)))
          = (((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 72 : ℝ) : ℂ)⁻¹) *
              (z2ToComplex (ame46Coeff a b c e) * star (z2ToComplex (ame46Coeff a' b' c e))) := by
            ring
        _ = _ := by rw [hscale]
    rw [hsum, h]
    change (72 : ℂ)⁻¹ * (if a = a' ∧ b = b' then (2 : ℂ) else 0) =
      if a = a' ∧ b = b' then ((6 : ℂ) ^ 2)⁻¹ else 0
    split_ifs <;> simp [htwo]
  · intro a c a' c'
    have h := checkOrth6_sound (fun a c b e => ame46Coeff a b c e) ame46_orth13 a c a' c'
    have hsum : ∑ b : ZMod 6, ∑ e : ZMod 6, ψ ![a, b, c, e] * star (ψ ![a', b, c', e]) =
        (72 : ℂ)⁻¹ * ∑ b : Fin 6, ∑ e : Fin 6,
          z2ToComplex (ame46Coeff a b c e) * star (z2ToComplex (ame46Coeff a' b c' e)) := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_mul']
      calc ((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * z2ToComplex (ame46Coeff a b c e) *
              (star ((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * star (z2ToComplex (ame46Coeff a' b c' e)))
          = (((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 72 : ℝ) : ℂ)⁻¹) *
              (z2ToComplex (ame46Coeff a b c e) * star (z2ToComplex (ame46Coeff a' b c' e))) := by
            ring
        _ = _ := by rw [hscale]
    rw [hsum, h]
    change (72 : ℂ)⁻¹ * (if a = a' ∧ c = c' then (2 : ℂ) else 0) =
      if a = a' ∧ c = c' then ((6 : ℂ) ^ 2)⁻¹ else 0
    split_ifs <;> simp [htwo]
  · intro a e a' e'
    have h := checkOrth6_sound (fun a e b c => ame46Coeff a b c e) ame46_orth14 a e a' e'
    have hsum : ∑ b : ZMod 6, ∑ c : ZMod 6, ψ ![a, b, c, e] * star (ψ ![a', b, c, e']) =
        (72 : ℂ)⁻¹ * ∑ b : Fin 6, ∑ c : Fin 6,
          z2ToComplex (ame46Coeff a b c e) * star (z2ToComplex (ame46Coeff a' b c e')) := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_mul']
      calc ((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * z2ToComplex (ame46Coeff a b c e) *
              (star ((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * star (z2ToComplex (ame46Coeff a' b c e')))
          = (((Real.sqrt 72 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 72 : ℝ) : ℂ)⁻¹) *
              (z2ToComplex (ame46Coeff a b c e) * star (z2ToComplex (ame46Coeff a' b c e'))) := by
            ring
        _ = _ := by rw [hscale]
    rw [hsum, h]
    change (72 : ℂ)⁻¹ * (if a = a' ∧ e = e' then (2 : ℂ) else 0) =
      if a = a' ∧ e = e' then ((6 : ℂ) ^ 2)⁻¹ else 0
    split_ifs <;> simp [htwo]

end RealAMEFourSix

/-! ### Complete `AME(4, d)` families via tensor-product closure -/

section AMEFourFamilies

private theorem exists_ame_four_cast {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin 4 → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3) :
    ∃ Q : QCode (Fin 4 → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  subst h; exact hQ

/-- **Existence of `AME(4, d)` for every `d ≥ 3` with `d % 4 ≠ 2`** (all odd `d ≥ 3` and all
multiples of `4`), combining `exists_ame_four_of_odd`, `exists_ame_four_of_primePow` for powers
of `2`, and tensor-product closure `exists_isQuditPure_mul`. -/
theorem exists_ame_four_of_mod_four_ne_two {d : ℕ} [NeZero d] (h3 : 3 ≤ d) (hmod : d % 4 ≠ 2) :
    ∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  let k := d.factorization 2
  have h2k_dvd : 2 ^ k ∣ d := Nat.ordProj_dvd d 2
  let m := d / 2 ^ k
  have hm_eq : 2 ^ k * m = d := Nat.mul_div_cancel' h2k_dvd
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2k1 : 2 ^ (k + 1) ∣ d := by
      rcases h2m with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [← hm_eq, ht, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne d)).1 h2k1
    omega
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero m := ⟨fun hm0 => by rw [hm0, mul_zero] at hm_eq; omega⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hodd : Odd d := by rw [← hm_eq, hk0, pow_zero, one_mul]; exact hm_odd
    exact exists_ame_four_of_odd d hodd
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rcases hm_odd with ⟨t, ht⟩
      have hd_eq : d = 4 * t + 2 := by rw [← hm_eq, hk1, ht]; ring
      exact hmod (by omega)
    have h4 : 3 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      omega
    have hpow := exists_ame_four_of_primePow Nat.prime_two hkpos h4
    by_cases hm1 : m = 1
    · exact exists_ame_four_cast (by rw [← hm_eq, hm1, mul_one]) hpow
    · exact exists_ame_four_cast hm_eq
        (exists_isQuditPure_mul hpow (exists_ame_four_of_odd m hm_odd))

/-- **Existence of `AME(4, d)` for every `d ≥ 3` divisible by `6`** (in particular every
`d = 6m`), combining `exists_ame_four_six`, `exists_ame_four_of_odd`,
`exists_ame_four_of_mod_four_ne_two`, and `exists_isQuditPure_mul`. -/
theorem exists_ame_four_of_dvd_six {d : ℕ} [NeZero d] (h6 : 6 ∣ d) :
    ∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  by_cases hmod : d % 4 = 2
  · rcases h6 with ⟨m, rfl⟩
    have : NeZero m := ⟨by rintro rfl; simp at hmod⟩
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      omega
    have hmul := exists_isQuditPure_mul exists_ame_four_six (exists_ame_four_of_odd m hm_odd)
    exact hmul
  · have h3 : 3 ≤ d := by
      rcases h6 with ⟨m, rfl⟩
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact NeZero.ne 0 rfl)
      omega
    exact exists_ame_four_of_mod_four_ne_two h3 hmod

/-- **Existence of `AME(4, d)` for every `d ≥ 3` with `d % 4 ≠ 2` or `3 ∣ d`**
(covering all odd `d ≥ 3`, all multiples of `4`, and all multiples of `6`, including `d = 6`). -/
theorem exists_ame_four_of_mod_four_ne_two_or_dvd_three {d : ℕ} [NeZero d]
    (h3 : 3 ≤ d) (h : d % 4 ≠ 2 ∨ 3 ∣ d) :
    ∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  rcases h with hmod | h3d
  · exact exists_ame_four_of_mod_four_ne_two h3 hmod
  · by_cases hmod : d % 4 = 2
    · have h2d : 2 ∣ d := by omega
      have h6 : 6 ∣ d := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact hcop.mul_dvd_of_dvd_of_dvd h2d h3d
      exact exists_ame_four_of_dvd_six h6
    · exact exists_ame_four_of_mod_four_ne_two h3 hmod

/-- **From a pair of orthogonal Latin squares to an `AME(4, d)` state:**
given `LatinSquares.HasMOLS d 2` (`L₁, L₂`), the uniform classical-support superposition
`|ψ⟩ = d⁻¹ ∑_{a, b} |a, b, L₁(a, b), L₂(a, b)⟩` spans a pure `((4, 1, 3))_d` code (`AME(4, d)`).
This is the classical-to-quantum bridge of Clarisse–Ghosh–Severini–Sudbery (2005) and
Huber–Grassl (Quantum 4, 284 (2020), §3). -/
theorem exists_ame_four_of_hasMOLS {d : ℕ} [NeZero d] (h : LatinSquares.HasMOLS d 2) :
    ∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  classical
  obtain ⟨α, iα, L, hα, hL, hLo⟩ := h
  let e : ZMod d ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hα])
  let L₁ : ZMod d → ZMod d → ZMod d := fun a b => e.symm (L 0 (e a) (e b))
  let L₂ : ZMod d → ZMod d → ZMod d := fun a b => e.symm (L 1 (e a) (e b))
  have hL₁ : LatinSquares.IsLatin L₁ :=
    ⟨fun a => e.symm.bijective.comp (((hL 0).1 (e a)).comp e.bijective),
     fun b => e.symm.bijective.comp (((hL 0).2 (e b)).comp e.bijective)⟩
  have hL₂ : LatinSquares.IsLatin L₂ :=
    ⟨fun a => e.symm.bijective.comp (((hL 1).1 (e a)).comp e.bijective),
     fun b => e.symm.bijective.comp (((hL 1).2 (e b)).comp e.bijective)⟩
  have hO : LatinSquares.Orthogonal L₁ L₂ :=
    (e.symm.bijective.prodMap e.symm.bijective).comp
      ((hLo 0 1 (by decide)).comp (e.bijective.prodMap e.bijective))
  let ψ : (Fin 4 → ZMod d) → ℂ := fun x =>
    if x 2 = L₁ (x 0) (x 1) ∧ x 3 = L₂ (x 0) (x 1) then (d : ℂ)⁻¹ else 0
  refine exists_ame_four_of_bipartitions ψ ?_ ?_ ?_
  · intro a b a' b'
    rw [sum_eq_single (L₁ a b)]
    · rw [sum_eq_single (L₂ a b)]
      · by_cases h : a = a' ∧ b = b'
        · rcases h with ⟨rfl, rfl⟩
          simp [ψ, sq]
        · have hnot : ¬(L₁ a b = L₁ a' b' ∧ L₂ a b = L₂ a' b') := by
            rintro ⟨h1, h2⟩
            have hp := hO.1 (a₁ := (a, b)) (a₂ := (a', b')) (Prod.ext h1 h2)
            exact h (Prod.mk.inj hp)
          simp [ψ, h, hnot]
      · intro u _ hu
        simp [ψ, hu]
      · simp
    · intro c _ hc
      refine sum_eq_zero fun u _ => ?_
      simp [ψ, hc]
    · simp
  · intro a c a' c'
    obtain ⟨b₀, hb₀⟩ := (hL₁.1 a).2 c
    rw [sum_eq_single b₀]
    · rw [sum_eq_single (L₂ a b₀)]
      · by_cases h : a = a' ∧ c = c'
        · rcases h with ⟨rfl, rfl⟩
          simp [ψ, hb₀, sq]
        · have hnot : ¬(c' = L₁ a' b₀ ∧ L₂ a b₀ = L₂ a' b₀) := by
            rintro ⟨h1, h2⟩
            have ha : a = a' := (hL₂.2 b₀).1 h2
            subst ha
            exact h ⟨rfl, hb₀.symm.trans h1.symm⟩
          simp [ψ, hb₀, h, hnot]
      · intro u _ hu
        simp [ψ, hu]
      · simp
    · intro b _ hb
      refine sum_eq_zero fun u _ => ?_
      have hne : c ≠ L₁ a b := fun h => hb ((hL₁.1 a).1 (h.symm.trans hb₀.symm))
      simp [ψ, hne]
    · simp
  · intro a u a' u'
    obtain ⟨b₀, hb₀⟩ := (hL₂.1 a).2 u
    rw [sum_eq_single b₀]
    · rw [sum_eq_single (L₁ a b₀)]
      · by_cases h : a = a' ∧ u = u'
        · rcases h with ⟨rfl, rfl⟩
          simp [ψ, hb₀, sq]
        · have hnot : ¬(L₁ a b₀ = L₁ a' b₀ ∧ u' = L₂ a' b₀) := by
            rintro ⟨h1, h2⟩
            have ha : a = a' := (hL₁.2 b₀).1 h1
            subst ha
            exact h ⟨rfl, hb₀.symm.trans h2.symm⟩
          simp [ψ, hb₀, h, hnot]
      · intro c _ hc
        simp [ψ, hc]
      · simp
    · intro b _ hb
      refine sum_eq_zero fun c _ => ?_
      have hne : u ≠ L₂ a b := fun h => hb ((hL₂.1 a).1 (h.symm.trans hb₀.symm))
      simp [ψ, hne]
    · simp

/-- **Universal existence of `AME(4, d)` for every local dimension `d ≥ 3`**:
combines the Bose–Shrikhande–Parker theorem (`LatinSquares.hasMOLS_two_of_ne_two_ne_six`) for all
`d ≠ 6` with the kernel-checked real `AME(4, 6)` state (`exists_ame_four_six`) at `d = 6`. -/
theorem exists_ame_four {d : ℕ} [NeZero d] (h3 : 3 ≤ d) :
    ∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  by_cases h6 : d = 6
  · subst h6
    exact exists_ame_four_six
  · exact exists_ame_four_of_hasMOLS
      (LatinSquares.hasMOLS_two_of_ne_two_ne_six d (by omega) h6)

/-- **Complete classification of 4-qudit `AME(4, d)` states across ALL local dimensions `d ≥ 2`**:
an `AME(4, d)` state (`((4, 1, 3))_d`, pure 1-dimensional code of distance `3`) exists if and only
if `3 ≤ d` (combining Higuchi–Sudbery's impossibility at `d = 2` via `three_le_dim_of_ame_four`,
Rather–Burchardt–Bruzda–Rajchel-Mieldzioć–Lakshminarayan–Życzkowski / Pandya's `AME(4, 6)` at
`d = 6`, and Bose–Shrikhande–Parker orthogonal Latin squares for all `d ≥ 3, d ≠ 6`). -/
theorem exists_ame_four_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨Q, hK, hP⟩
    exact three_le_dim_of_ame_four Q hd hK hP (by simp)
  · exact exists_ame_four

/-- **Sharp classical-vs-quantum separation for Euler's thirty-six officers problem** (Tarry 1900;
Rather–Burchardt–Bruzda–Rajchel-Mieldzioć–Lakshminarayan–Życzkowski, Phys. Rev. Lett. 128, 080507
(2022); Pandya, arXiv:2610.16673): there is no classical pair of orthogonal Latin squares of order
`6` (`¬ LatinSquares.HasMOLS 6 2`), yet a four-quhex `AME(4, 6)` state exists. -/
theorem not_hasMOLS_six_and_exists_ame_four_six :
    ¬ LatinSquares.HasMOLS 6 2 ∧
      ∃ Q : QCode (Fin 4 → ZMod 6), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 :=
  ⟨LatinSquares.not_hasMOLS_six_two, exists_ame_four_six⟩

/-- **Complete classification of `AME(4, d)` for `2 ≤ d ≤ 9`** (special case of
`exists_ame_four_iff`). -/
theorem exists_ame_four_iff_of_le_nine {d : ℕ} [NeZero d] (hd : 2 ≤ d) (_hle : d ≤ 9) :
    (∃ Q : QCode (Fin 4 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3) ↔ 3 ≤ d :=
  exists_ame_four_iff hd

end AMEFourFamilies

end QCode
