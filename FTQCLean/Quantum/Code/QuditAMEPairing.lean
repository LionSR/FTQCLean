/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QuditStabAMEHigher
import FTQCLean.Quantum.Code.RainsEvenSubcode
import FTQCLean.Codes.Zoo.Distance5
import FTQCLean.Stabilizer.PropagationRules

/-!
# Universal AME-to-MDS puncturing, pure-code pairing, and nested RS quantum MDS codes

This file develops the general multi-dimensional uniform-marginal calculus for pure qudit quantum
codes `((n, K, δ))_d` (arbitrary finite dimension `d ≥ 1`, prime or composite, stabilizer or
nonadditive) and applies it to construct new families of quantum MDS codes and composite AME states:

* **Multi-dimensional uniform-marginal characterization**
  (`QCode.isQuditPure_range_iff_isUniformMarginalIso`): for any isometry
  `V : Matrix (ι → ZMod d) α ℂ` (`Vᴴ * V = 1`), the code `range V.mulVecLin` has `IsQuditPure d'`
  if and only if every subsystem `S` of size `< d'` satisfies the orthogonal uniform-marginal
  identity `∑_{c ∈ Sᶜ} V (r, c) a * star (V (r', c) b) = δ_{a,b} δ_{r,r'} d^{-|S|}`.
* **General tensor-product closure of pure `((n, K, δ))_d` codes**
  (`QCode.exists_isQuditPure_mul_general`): combines a pure `((n, K₁, δ))_{d₁}` code and a pure
  `((n, K₂, δ))_{d₂}` code into a pure `((n, K₁ K₂, δ))_{d₁ d₂}` code, generalizing
  `QCode.exists_isQuditPure_mul` from `K₁ = K₂ = 1` to arbitrary code dimensions `K₁, K₂`.
* **Universal AME-to-MDS puncturing** (Rains, IEEE TIT 45 (1999); Huber–Grassl,
  *Quantum* **4**, 284 (2020), Proposition 18): `QCode.exists_pure_pred_of_ame_even` slices one
  qudit off *any* `AME(2δ + 2, d)` state (prime or composite `d ≥ 1`, stabilizer or nonadditive) to
  produce a pure `((2δ + 1, d, δ + 1))_d` quantum MDS code; as an immediate corollary,
  `QCode.exists_ame_pred_of_ame_even` proves `AME(2δ + 2, d) → AME(2δ + 1, d)` for every `δ` and
  every `d ≥ 1`.
* **Universal nested-Reed–Solomon pure quantum MDS codes**
  (`QCode.exists_isQuditPure_of_nestedClassicalMDS`,
  `QCode.exists_pure_quantumMDS_of_primePow_ge`,
  `QCode.exists_pure_quantumMDS_of_primePow_factors_ge`): for every `n, δ` with `2δ ≤ n` and every
  prime power `q ≥ n` (and every composite `d` whose prime-power factors are all `≥ n`), coset
  superpositions of nested Reed–Solomon codes `GRS_δ ⊆ GRS_{n - δ}` construct a pure
  `((n, d^{n - 2δ}, δ + 1))_d` quantum MDS code saturating the quantum Singleton bound.
* **Universal pure-code pairing theorem** (Huber–Grassl, *Quantum* **4**, 284 (2020),
  Proposition 21): `QCode.exists_ame_mul_of_weightCoeff_zero_and_pure` pairs any `K`-dimensional
  code `C₁` on `d₁`-level qudits whose weight enumerator vanishes on `1 ≤ j ≤ δ`
  (`C₁.quditWeightCoeff j = 0`) with any pure `((n, K', δ + 1))_{d₂}` code `C₂` (`K ≤ K'`) via
  `|Ψ⟩ = K^{-1/2} ∑_a |e_a⟩_{C₁} ⊗ |f_a⟩_{C₂}` to produce an `AME(n, d₁ d₂)` state.
* **Application to `AME(9, d)` (`d ≠ 2, 6`) and `AME(11, 2q)` (`d ≡ 2 mod 4`)**:
  * Pairing the extremal `[[11, 1, 5]]₂` dodecacode (`Zoo.Dodecacode1115.code`, whose
    `A₁ = … = A₅ = 0` follows from Rains's Theorem 15 in `RainsEvenSubcode.lean`) with the
    punctured `((11, q, 6))_q` quantum MDS code gives
    `QCode.exists_ame_eleven_two_mul_of_primePow_factors_ge_five` (`AME(11, 2q)` for every `q` with
    prime-power factors `≥ 5`) and `QCode.exists_ame_eleven_of_odd_primePow_factors_ge_five`
    (`AME(11, d)` for every `d ≥ 4` whose odd prime-power factors are all `≥ 5`).
  * Pairing a 7-generator cyclic `[[9, 2]]₂` stabilizer code (`K = 4`, weight distribution
    `{5: 18, 6: 36, 7: 36, 8: 27, 9: 10}`, hence `A₁ = … = A₄ = 0`) with the punctured
    `((9, q, 5))_q` quantum MDS code gives `QCode.exists_ame_nine_two_mul` (`AME(9, 2q)` for every
    `q ≥ 4` with `q % 4 ≠ 2`, covering `AME(9, 10)`, `AME(9, 14)`, `AME(9, 18)`, ...) and
    `QCode.exists_ame_nine_of_ne_two_ne_six` (**`AME(9, d)` exists for every positive integer
    `d ≠ 2, 6`**).
-/

open Finset Function Matrix Module Polynomial
open scoped ComplexOrder

namespace QCode

/-! ### Multi-dimensional uniform-marginal characterization of pure qudit codes -/

section UniformMarginalIso

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable {d : ℕ} [NeZero d]

/-- Orthogonal uniform-marginal condition on subsystem `S` for the columns of an isometry
`V : Matrix (ι → ZMod d) α ℂ`: tracing out `Sᶜ` yields `δ_{a, b} · d^{-|S|} I`. -/
def IsUniformMarginalIso (V : Matrix (ι → ZMod d) α ℂ) (S : Finset ι) : Prop :=
  ∀ a b : α, ∀ r r' : {i // i ∈ S} → ZMod d,
    ∑ c : {i // i ∉ S} → ZMod d, V (mergeCfg S r c) a * star (V (mergeCfg S r' c) b) =
      if a = b ∧ r = r' then ((d : ℂ) ^ S.card)⁻¹ else 0

private theorem sigma_braket_pair_eq (φ ψ : (ι → ZMod d) → ℂ) (v : Symp ι (ZMod d)) :
    star φ ⬝ᵥ (QuditPauli.sigma v *ᵥ ψ) =
      ∑ s : ι → ZMod d, star (φ (s + Symp.x v)) *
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

private theorem isQuditPure_range_iff_braket {V : Matrix (ι → ZMod d) α ℂ} (hV : Vᴴ * V = 1)
    {d' : ℕ} :
    QCode.IsQuditPure (LinearMap.range V.mulVecLin : QCode (ι → ZMod d)) d' ↔
      ∀ v : Symp ι (ZMod d), 0 < Symp.weight v → Symp.weight v < d' →
        ∀ b a : α, star (fun x => V x b) ⬝ᵥ (QuditPauli.sigma v *ᵥ (fun x => V x a)) = 0 := by
  let Q : QCode (ι → ZMod d) := LinearMap.range V.mulVecLin
  have hproj : Q.projMatrix = V * Vᴴ := Submodule.projMatrix_eq_mul_conjTranspose hV rfl
  rw [Q.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix]
  refine forall₃_congr fun v _ _ => ?_
  have hentry : ∀ b a : α, (Vᴴ * QuditPauli.sigma v * V) b a =
      star (fun x => V x b) ⬝ᵥ (QuditPauli.sigma v *ᵥ (fun x => V x a)) := fun b a => by
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
      sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  constructor
  · intro h0 b a
    have h1 : Vᴴ * (Q.projMatrix * QuditPauli.sigma v * Q.projMatrix) * V = 0 := by
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : Vᴴ * (Q.projMatrix * QuditPauli.sigma v * Q.projMatrix) * V =
        Vᴴ * QuditPauli.sigma v * V := by
      rw [hproj]
      calc Vᴴ * (V * Vᴴ * QuditPauli.sigma v * (V * Vᴴ)) * V
          = (Vᴴ * V) * (Vᴴ * QuditPauli.sigma v * V) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
        _ = Vᴴ * QuditPauli.sigma v * V := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    rw [h2] at h1
    rw [← hentry b a, h1, Matrix.zero_apply]
  · intro h0
    have hmat : Vᴴ * QuditPauli.sigma v * V = 0 := by
      ext b a
      rw [hentry b a, h0 b a, Matrix.zero_apply]
    rw [hproj]
    calc V * Vᴴ * QuditPauli.sigma v * (V * Vᴴ)
        = V * (Vᴴ * QuditPauli.sigma v * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmat, Matrix.mul_zero, Matrix.zero_mul]

/-- **Multi-dimensional uniform-marginal characterization of pure qudit codes**:
for an isometry `V : Matrix (ι → ZMod d) α ℂ` (`Vᴴ * V = 1`), the code `range V.mulVecLin` is
pure to distance `d'` if and only if every subsystem `S` of size `< d'` satisfies
`IsUniformMarginalIso V S`. -/
theorem isQuditPure_range_iff_isUniformMarginalIso {V : Matrix (ι → ZMod d) α ℂ} (hV : Vᴴ * V = 1)
    {d' : ℕ} :
    QCode.IsQuditPure (LinearMap.range V.mulVecLin : QCode (ι → ZMod d)) d' ↔
      ∀ S : Finset ι, S.card < d' → IsUniformMarginalIso V S := by
  rw [isQuditPure_range_iff_braket hV]
  constructor
  · intro hpure S hcard a b
    let M : Matrix ({i // i ∈ S} → ZMod d) ({i // i ∈ S} → ZMod d) ℂ :=
      Matrix.of fun r r' =>
        ∑ c : {i // i ∉ S} → ZMod d, V (mergeCfg S r c) a * star (V (mergeCfg S r' c) b)
    have htr0 : M.trace = if a = b then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag, M, Matrix.of_apply]
      rw [← Fintype.sum_prod_type (f := fun p : ({i // i ∈ S} → ZMod d) ×
        ({i // i ∉ S} → ZMod d) =>
          V (mergeCfg S p.fst p.snd) a * star (V (mergeCfg S p.fst p.snd) b))]
      rw [← Fintype.sum_equiv (splitCfgEquiv S)
        (fun x => star (V x b) * V x a)
        (fun p => V (mergeCfg S p.fst p.snd) a * star (V (mergeCfg S p.fst p.snd) b))
        (fun x => by
          have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
            (splitCfgEquiv S).left_inv x
          rw [hx, mul_comm])]
      have hba := congrFun (congrFun hV b) a
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, eq_comm] using hba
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
      -- Note `Mᴴ` swaps `a` and `b`, so `tr (σ_uᴴ M) = star (tr (σ_u Mᴴ)) = star ⟨e_a, σ_v e_b⟩`.
      have htr_Mconj : (QuditPauli.sigma u * Mᴴ).trace =
          star (fun x => V x a) ⬝ᵥ (QuditPauli.sigma v *ᵥ (fun x => V x b)) := by
        rw [sigma_braket_pair_eq, Fintype.sum_equiv (splitCfgEquiv S)
          _ (fun p => star (V (mergeCfg S p.fst p.snd + Symp.x v) a) *
            (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mergeCfg S p.fst p.snd) *
              V (mergeCfg S p.fst p.snd) b))
          (fun x => by
            have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
              (splitCfgEquiv S).left_inv x
            rw [hx]), Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, M,
          Matrix.of_apply, star_sum, star_mul', star_star]
        have happly : ∀ r r', QuditPauli.sigma u r r' =
            if r = r' + Symp.x u then QuditPauli.phaseChar d (Symp.z u ⬝ᵥ r') else 0 :=
          fun r r' => by simp [QuditPauli.sigma, QuditPauli.toMatrix_apply, GenPauli.ofSymp]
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
          ((QuditPauli.sigma u)ᴴ * M).trace = star ((QuditPauli.sigma u * Mᴴ).trace) := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.trace_mul_comm]
      rw [hconj_tr, htr_Mconj, hpure v hpos hlt a b, star_zero]
    have hM_eq : M = (if a = b then ((d : ℂ) ^ S.card)⁻¹ else 0) • (1 : Matrix _ _ ℂ) := by
      have hexp := QuditPauli.eq_sum_trace_smul_sigma M
      rw [sum_eq_single (0 : Symp {i // i ∈ S} (ZMod d))] at hexp
      · rw [QuditPauli.sigma_zero, conjTranspose_one, Matrix.one_mul, htr0, Fintype.card_coe]
          at hexp
        split_ifs at hexp with hab
        · simpa [hab] using hexp
        · simpa [hab] using hexp
      · intro u _ hu; rw [htr_sigma u hu, mul_zero, zero_smul]
      · simp
    intro r r'
    have h := congrFun (congrFun hM_eq r) r'
    by_cases hab : a = b <;> by_cases hrr : r = r' <;>
      simpa [M, Matrix.smul_apply, Matrix.one_apply, hab, hrr] using h
  · intro hunif v hpos hlt b a
    let S := Symp.support v
    have hS : S.card < d' := by simpa [S, Symp.weight] using hlt
    have hm := hunif S hS a b
    rw [sigma_braket_pair_eq, Fintype.sum_equiv (splitCfgEquiv S)
      _ (fun p => star (V (mergeCfg S p.fst p.snd + Symp.x v) b) *
        (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mergeCfg S p.fst p.snd) *
          V (mergeCfg S p.fst p.snd) a))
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
          star (V (mergeCfg S r c + Symp.x v) b) *
            (QuditPauli.phaseChar d (Symp.z v ⬝ᵥ mergeCfg S r c) * V (mergeCfg S r c) a) =
        QuditPauli.phaseChar d (zS ⬝ᵥ r) *
          (if a = b ∧ r = r + xS then ((d : ℂ) ^ S.card)⁻¹ else 0) := fun r => by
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
    by_cases hab : a = b
    · subst hab
      by_cases hx0 : xS = 0
      · have hz0 : zS ≠ 0 := by
          intro hz
          obtain ⟨i, hi⟩ := card_pos.1 hpos
          rw [Symp.mem_support] at hi
          rcases hi with hxi | hzi
          · exact hxi (congrFun hx0 ⟨i, Symp.mem_support.2 (Or.inl hxi)⟩)
          · exact hzi (congrFun hz ⟨i, Symp.mem_support.2 (Or.inr hzi)⟩)
        simp only [hx0, add_zero, true_and, ↓reduceIte, ← sum_mul]
        rw [sum_phaseChar_dotProduct_eq_zero hz0, zero_mul]
      · refine sum_eq_zero fun r _ => ?_
        have hne : r ≠ r + xS := fun h => hx0 (by
          funext i; have := congrFun h i
          simp only [Pi.add_apply] at this
          exact add_eq_left.1 this.symm)
        simp [hne]
    · simp [hab]

omit [Fintype α] in
/-- Downward closure of `IsUniformMarginalIso`: if `T` has uniform orthogonal marginals and
`S ⊆ T`, then `S` also has uniform orthogonal marginals. -/
theorem isUniformMarginalIso_of_subset {V : Matrix (ι → ZMod d) α ℂ} {S T : Finset ι}
    (hST : S ⊆ T) (hT : IsUniformMarginalIso V T) : IsUniformMarginalIso V S := by
  intro a b r r'
  let eOut : ({i // i ∉ S} → ZMod d) ≃
      ({i // i ∈ T ∧ i ∉ S} → ZMod d) × ({i // i ∉ T} → ZMod d) :=
    { toFun := fun c => (fun i => c ⟨i.val, i.property.2⟩,
        fun i => c ⟨i.val, fun h => i.property (hST h)⟩)
      invFun := fun p i => if h : i.val ∈ T then p.fst ⟨i.val, h, i.property⟩
        else p.snd ⟨i.val, h⟩
      left_inv := fun c => by funext ⟨i, hi⟩; by_cases h : i ∈ T <;> simp [h]
      right_inv := fun p => by
        ext ⟨i, hi⟩
        · simp [hi.1]
        · simp [hi] }
  let extR (r : {i // i ∈ S} → ZMod d) (m : {i // i ∈ T ∧ i ∉ S} → ZMod d) :
      {i // i ∈ T} → ZMod d :=
    fun i => if h : i.val ∈ S then r ⟨i.val, h⟩ else m ⟨i.val, i.property, h⟩
  have hmerge : ∀ (r : {i // i ∈ S} → ZMod d) (m : {i // i ∈ T ∧ i ∉ S} → ZMod d)
      (cT : {i // i ∉ T} → ZMod d),
      mergeCfg S r (eOut.symm (m, cT)) = mergeCfg T (extR r m) cT := fun r m cT => by
    funext i
    by_cases hS : i ∈ S
    · have hT' : i ∈ T := hST hS
      simp [mergeCfg, hS, hT', extR]
    · by_cases hT' : i ∈ T
      · simp [mergeCfg, hS, hT', extR, eOut]
      · simp [mergeCfg, hS, hT', eOut]
  rw [Fintype.sum_equiv eOut _
    (fun p => V (mergeCfg T (extR r p.fst) p.snd) a *
      star (V (mergeCfg T (extR r' p.fst) p.snd) b))
    (fun c => by
      have hc : eOut.symm (eOut c) = c := eOut.left_inv c
      conv_lhs => rw [← hc]
      rw [hmerge, hmerge]), Fintype.sum_prod_type]
  have hinner : ∀ m : {i // i ∈ T ∧ i ∉ S} → ZMod d,
      ∑ cT : {i // i ∉ T} → ZMod d,
        V (mergeCfg T (extR r m) cT) a * star (V (mergeCfg T (extR r' m) cT) b) =
      if a = b ∧ r = r' then ((d : ℂ) ^ T.card)⁻¹ else 0 := fun m => by
    rw [hT a b (extR r m) (extR r' m)]
    have hiff : (extR r m = extR r' m) ↔ r = r' := by
      constructor
      · intro h; funext i
        have := congrFun h ⟨i.val, hST i.property⟩
        simpa [extR, i.property] using this
      · rintro rfl; rfl
    simp only [hiff]
  simp_rw [hinner]
  have hcard_diff : Fintype.card ({i // i ∈ T ∧ i ∉ S} → ZMod d) = d ^ (T.card - S.card) := by
    rw [Fintype.card_fun, ZMod.card]
    have hsub_eq : Fintype.card {i // i ∈ T ∧ i ∉ S} = (T \ S).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.val, mem_sdiff.2 x.property⟩
          invFun := fun x => ⟨x.val, mem_sdiff.1 x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hsub_eq, card_sdiff_of_subset hST]
  by_cases hcond : a = b ∧ r = r'
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, sum_const, card_univ, hcard_diff, nsmul_eq_mul, Nat.cast_pow]
    have hle : S.card ≤ T.card := card_le_card hST
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have hpow : (d : ℂ) ^ T.card = (d : ℂ) ^ (T.card - S.card) * (d : ℂ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd), one_mul]
  · simp only [hcond, ↓reduceIte, sum_const_zero]

omit [Fintype α] in
/-- `IsUniformMarginalIso V ∅` is equivalent to `Vᴴ * V = 1`. -/
theorem isometry_of_isUniformMarginalIso_empty {V : Matrix (ι → ZMod d) α ℂ}
    (h0 : IsUniformMarginalIso V ∅) : Vᴴ * V = 1 := by
  ext b a
  let r0 : {i // i ∈ (∅ : Finset ι)} → ZMod d := fun i => absurd i.property (notMem_empty i.val)
  have h' := h0 a b r0 r0
  have heq : (∑ c : {i // i ∉ (∅ : Finset ι)} → ZMod d,
      V (mergeCfg ∅ r0 c) a * star (V (mergeCfg ∅ r0 c) b)) = (Vᴴ * V) b a := by
    let e0 : (ι → ZMod d) ≃ ({i // i ∉ (∅ : Finset ι)} → ZMod d) :=
      { toFun := fun x i => x i.val
        invFun := fun c i => c ⟨i, notMem_empty i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv e0 (fun x => star (V x b) * V x a) _ fun x => by
      have hm : mergeCfg ∅ r0 (e0 x) = x := by
        funext i; simp [mergeCfg, e0]
      rw [hm, mul_comm]]
    rfl
  rw [heq] at h'
  by_cases hab : a = b
  · subst hab; simpa [Matrix.one_apply] using h'
  · have hba : b ≠ a := Ne.symm hab
    simpa [Matrix.one_apply, hab, hba] using h'

/-- Any subcode `Q' ≤ Q` inherits `IsQuditPure d'` from `Q`. -/
theorem IsQuditPure.mono_subcode {Q' Q : QCode (ι → ZMod d)} (hle : Q' ≤ Q) {d' : ℕ}
    (hP : Q.IsQuditPure d') : Q'.IsQuditPure d' := by
  rw [Q'.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix]
  rw [Q.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix] at hP
  intro v hpos hlt
  have hQ'Q : Q'.projMatrix * Q.projMatrix = Q'.projMatrix := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun ψ => ?_
    simp only [Matrix.mulVecLin_apply, ← mulVec_mulVec]
    refine eq_of_forall_star_dotProduct_eq
      (Q'.projMatrix_mulVec_mem _) (Q'.projMatrix_mulVec_mem _) fun φ hφ => ?_
    rw [Q'.star_dotProduct_projMatrix_mulVec hφ, Q'.star_dotProduct_projMatrix_mulVec hφ,
      Q.star_dotProduct_projMatrix_mulVec (hle hφ)]
  have hQQ' : Q.projMatrix * Q'.projMatrix = Q'.projMatrix := by
    have h := congrArg Matrix.conjTranspose hQ'Q
    simpa [conjTranspose_mul, Submodule.conjTranspose_projMatrix] using h
  calc Q'.projMatrix * QuditPauli.sigma v * Q'.projMatrix
      = (Q'.projMatrix * Q.projMatrix) * QuditPauli.sigma v * (Q.projMatrix * Q'.projMatrix) := by
          rw [hQ'Q, hQQ']
    _ = Q'.projMatrix * (Q.projMatrix * QuditPauli.sigma v * Q.projMatrix) * Q'.projMatrix := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hP v hpos hlt, Matrix.mul_zero, Matrix.zero_mul]

end UniformMarginalIso

/-! ### General tensor-product closure of pure `((n, K, δ))_d` codes -/

section GeneralTensorClosure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General tensor-product closure of pure qudit quantum codes**:
if a pure `((n, K₁, δ))_{d₁}` code and a pure `((n, K₂, δ))_{d₂}` code exist on the same register
`ι`, then a pure `((n, K₁ * K₂, δ))_{d₁ * d₂}` code exists on `ι` (no primality or stabilizer
hypothesis). -/
theorem exists_isQuditPure_mul_general {d₁ d₂ K₁ K₂ δ : ℕ} [NeZero d₁] [NeZero d₂]
    (h₁ : ∃ Q₁ : QCode (ι → ZMod d₁), finrank ℂ Q₁ = K₁ ∧ Q₁.IsQuditPure δ)
    (h₂ : ∃ Q₂ : QCode (ι → ZMod d₂), finrank ℂ Q₂ = K₂ ∧ Q₂.IsQuditPure δ) :
    ∃ Q : QCode (ι → ZMod (d₁ * d₂)), finrank ℂ Q = K₁ * K₂ ∧ Q.IsQuditPure δ := by
  have : NeZero (d₁ * d₂) := ⟨mul_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  obtain ⟨Q₁, hK₁, hP₁⟩ := h₁
  obtain ⟨Q₂, hK₂, hP₂⟩ := h₂
  obtain ⟨V₁, hV₁, hR₁⟩ := Q₁.exists_isometry_range_eq
  obtain ⟨V₂, hV₂, hR₂⟩ := Q₂.exists_isometry_range_eq
  rw [← hR₁, isQuditPure_range_iff_isUniformMarginalIso hV₁] at hP₁
  rw [← hR₂, isQuditPure_range_iff_isUniformMarginalIso hV₂] at hP₂
  let e : ZMod (d₁ * d₂) ≃ ZMod d₁ × ZMod d₂ :=
    Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_prod])
  let V : Matrix (ι → ZMod (d₁ * d₂)) (Fin (finrank ℂ Q₁) × Fin (finrank ℂ Q₂)) ℂ :=
    Matrix.of fun x p =>
      V₁ (fun i => (e (x i)).fst) p.fst * V₂ (fun i => (e (x i)).snd) p.snd
  have hV : Vᴴ * V = 1 := by
    let ePi : (ι → ZMod (d₁ * d₂)) ≃ (ι → ZMod d₁) × (ι → ZMod d₂) :=
      { toFun := fun x => (fun i => (e (x i)).fst, fun i => (e (x i)).snd)
        invFun := fun p i => e.symm (p.fst i, p.snd i)
        left_inv := fun x => by funext i; simp
        right_inv := fun p => by ext i <;> simp }
    ext ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply, star_mul']
    rw [Fintype.sum_equiv ePi _ (fun q =>
        (star (V₁ q.fst b₁) * V₁ q.fst a₁) * (star (V₂ q.snd b₂) * V₂ q.snd a₂))
        (fun x => by simp only [ePi, Equiv.coe_fn_mk]; ring), Fintype.sum_prod_type]
    have hfac : (∑ x₁ : ι → ZMod d₁, ∑ x₂ : ι → ZMod d₂,
        (star (V₁ x₁ b₁) * V₁ x₁ a₁) * (star (V₂ x₂ b₂) * V₂ x₂ a₂)) =
        ((V₁ᴴ * V₁) b₁ a₁) * ((V₂ᴴ * V₂) b₂ a₂) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, sum_mul]
      exact sum_congr rfl fun x₁ _ => (mul_sum ..).symm
    rw [hfac, hV₁, hV₂]
    by_cases h1 : b₁ = a₁ <;> by_cases h2 : b₂ = a₂ <;> simp [Matrix.one_apply, h1, h2]
  refine ⟨LinearMap.range V.mulVecLin, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (mulVec_injective_of_isometry hV),
      Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hK₁, hK₂]
  · rw [isQuditPure_range_iff_isUniformMarginalIso hV]
    intro S hS ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ r r'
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
    have hsplit : ∀ (r : {i // i ∈ S} → ZMod (d₁ * d₂)) (c : {i // i ∉ S} → ZMod (d₁ * d₂)),
        (fun i => (e (mergeCfg S r c i)).fst) = mergeCfg S (fun i => (e (r i)).fst) (eC c).fst ∧
        (fun i => (e (mergeCfg S r c i)).snd) = mergeCfg S (fun i => (e (r i)).snd) (eC c).snd :=
      fun r c => ⟨by funext i; simp only [mergeCfg, eC]; split_ifs <;> rfl,
                  by funext i; simp only [mergeCfg, eC]; split_ifs <;> rfl⟩
    rw [Fintype.sum_equiv eC _ (fun p =>
      (V₁ (mergeCfg S r₁ p.fst) a₁ * star (V₁ (mergeCfg S r₁' p.fst) b₁)) *
      (V₂ (mergeCfg S r₂ p.snd) a₂ * star (V₂ (mergeCfg S r₂' p.snd) b₂)))
      (fun c => by
        obtain ⟨hf1, hs1⟩ := hsplit r c
        obtain ⟨hf2, hs2⟩ := hsplit r' c
        simp only [V, Matrix.of_apply, hf1, hs1, hf2, hs2, star_mul', r₁, r₂, r₁', r₂']
        ring), Fintype.sum_prod_type]
    have hfac : (∑ c₁ : {i // i ∉ S} → ZMod d₁, ∑ c₂ : {i // i ∉ S} → ZMod d₂,
        (V₁ (mergeCfg S r₁ c₁) a₁ * star (V₁ (mergeCfg S r₁' c₁) b₁)) *
        (V₂ (mergeCfg S r₂ c₂) a₂ * star (V₂ (mergeCfg S r₂' c₂) b₂))) =
        (∑ c₁, V₁ (mergeCfg S r₁ c₁) a₁ * star (V₁ (mergeCfg S r₁' c₁) b₁)) *
        (∑ c₂, V₂ (mergeCfg S r₂ c₂) a₂ * star (V₂ (mergeCfg S r₂' c₂) b₂)) := by
      rw [sum_mul]; exact sum_congr rfl fun c₁ _ => (mul_sum ..).symm
    rw [hfac, hP₁ S hS a₁ b₁ r₁ r₁', hP₂ S hS a₂ b₂ r₂ r₂']
    have hrr_iff : (r = r') ↔ (r₁ = r₁' ∧ r₂ = r₂') := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext i
        apply e.injective
        exact Prod.ext (congrFun h1 i) (congrFun h2 i)
    by_cases h1 : a₁ = b₁ ∧ r₁ = r₁' <;> by_cases h2 : a₂ = b₂ ∧ r₂ = r₂'
    · rcases h1 with ⟨rfl, h1⟩
      rcases h2 with ⟨rfl, h2⟩
      have hrr : r = r' := hrr_iff.2 ⟨h1, h2⟩
      simp only [h1, h2, hrr, and_self, ↓reduceIte, Nat.cast_mul, mul_pow, mul_inv]
    · rcases h1 with ⟨rfl, h1⟩
      have hcond : ¬ ((a₁, a₂) = (a₁, b₂) ∧ r = r') := by
        rintro ⟨hab, hrr⟩
        exact h2 ⟨congrArg Prod.snd hab, (hrr_iff.1 hrr).2⟩
      simp only [h1, h2, hcond, and_self, ↓reduceIte, mul_zero]
    · rcases h2 with ⟨rfl, h2⟩
      have hcond : ¬ ((a₁, a₂) = (b₁, a₂) ∧ r = r') := by
        rintro ⟨hab, hrr⟩
        exact h1 ⟨congrArg Prod.fst hab, (hrr_iff.1 hrr).1⟩
      simp only [h1, h2, hcond, and_self, ↓reduceIte, zero_mul]
    · have hcond : ¬ ((a₁, a₂) = (b₁, b₂) ∧ r = r') := by
        rintro ⟨hab, hrr⟩
        exact h1 ⟨congrArg Prod.fst hab, (hrr_iff.1 hrr).1⟩
      simp only [h1, h2, hcond, ↓reduceIte, zero_mul]

end GeneralTensorClosure

/-! ### Universal AME-to-MDS puncturing (`AME(2δ + 2, d) → ((2δ + 1, d, δ + 1))_d`) -/

section UniversalPuncturing

/-- **Universal AME-to-MDS puncturing** (Rains 1999; Huber–Grassl, *Quantum* **4**, 284 (2020),
Proposition 18): slicing off one qudit from *any* `AME(2δ + 2, d)` state (`finrank = 1`,
`IsQuditPure (δ + 2)`, for arbitrary prime or composite `d ≥ 1`, stabilizer or nonadditive) yields
a pure `((2δ + 1, d, δ + 1))_d` quantum MDS code (`finrank = d`, `IsQuditPure (δ + 1)`). -/
theorem exists_pure_pred_of_ame_even {δ d : ℕ} [NeZero d]
    (h : ∃ Q : QCode (Fin (2 * δ + 2) → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (δ + 2)) :
    ∃ Q' : QCode (Fin (2 * δ + 1) → ZMod d), finrank ℂ Q' = d ∧ Q'.IsQuditPure (δ + 1) := by
  obtain ⟨Q, hK, hP⟩ := h
  obtain ⟨V₀, hV₀, hR₀⟩ := Q.exists_isometry_range_eq
  rw [← hR₀, isQuditPure_range_iff_isUniformMarginalIso hV₀] at hP
  let i0 : Fin (finrank ℂ Q) := ⟨0, by omega⟩
  let ψ : (Fin (2 * δ + 2) → ZMod d) → ℂ := fun x => V₀ x i0
  have hUnif : ∀ T : Finset (Fin (2 * δ + 2)), T.card < δ + 2 → IsUniformMarginal ψ T := by
    intro T hT r r'
    simpa [ψ] using hP T hT i0 i0 r r'
  let sc : ℂ := ((Real.sqrt (d : ℝ) : ℝ) : ℂ)
  have hsc_sq : sc * star sc = (d : ℂ) := by
    dsimp only [sc]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  let V : Matrix (Fin (2 * δ + 1) → ZMod d) (ZMod d) ℂ :=
    Matrix.of fun x a => sc * ψ (Fin.snoc x a)
  have hMargV : ∀ S : Finset (Fin (2 * δ + 1)), S.card < δ + 1 → IsUniformMarginalIso V S := by
    intro S hS a b r r'
    let last : Fin (2 * δ + 2) := Fin.last (2 * δ + 1)
    let T : Finset (Fin (2 * δ + 2)) := insert last (S.map Fin.castSuccEmb)
    have hlast_not : last ∉ S.map Fin.castSuccEmb := by
      simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro i _
      exact Fin.castSucc_ne_last i
    have hTcard : T.card = S.card + 1 := by
      rw [card_insert_of_notMem hlast_not, card_map]
    have hTlt : T.card < δ + 2 := by omega
    -- Bijection between `Sᶜ` and `Tᶜ` via `Fin.castSucc`.
    let eCompl : ({i // i ∉ S} → ZMod d) ≃ ({j // j ∉ T} → ZMod d) :=
      { toFun := fun c j =>
          have hne : j.val ≠ last := fun h => j.property (h ▸ mem_insert_self last _)
          c ⟨j.val.castPred hne, fun hi => j.property (mem_insert_of_mem
            (mem_map.2 ⟨j.val.castPred hne, hi, by simp⟩))⟩
        invFun := fun c' i =>
          c' ⟨i.val.castSucc, fun hTmem => by
            rcases mem_insert.1 hTmem with h1 | h2
            · exact Fin.castSucc_ne_last i.val h1
            · obtain ⟨k, hk, hkeq⟩ := mem_map.1 h2
              exact i.property (Fin.castSucc_injective _ hkeq ▸ hk)⟩
        left_inv := fun c => by funext ⟨i, hi⟩; simp
        right_inv := fun c' => by
          funext ⟨j, hj⟩
          have hne : j ≠ last := fun h => hj (h ▸ mem_insert_self last _)
          simp [Fin.castSucc_castPred j hne] }
    let rT (r : {i // i ∈ S} → ZMod d) (a : ZMod d) : {j // j ∈ T} → ZMod d :=
      fun j =>
        if h : j.val = last then a
        else r ⟨j.val.castPred h, by
          rcases mem_insert.1 j.property with h1 | h2
          · exact absurd h1 h
          · obtain ⟨k, hk, hkeq⟩ := mem_map.1 h2
            have hkp : k = j.val.castPred h := by
              apply Fin.castSucc_injective
              rw [Fin.castSucc_castPred j.val h]
              exact hkeq
            exact hkp ▸ hk⟩
    have hsnoc : ∀ (r : {i // i ∈ S} → ZMod d) (a : ZMod d) (c : {i // i ∉ S} → ZMod d),
        Fin.snoc (mergeCfg S r c) a = mergeCfg T (rT r a) (eCompl c) := fun r a c => by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hmem : last ∈ T := mem_insert_self last _
        simp [Fin.snoc_last, mergeCfg, hmem, rT, last]
      · simp only [Fin.snoc_castSucc]
        by_cases hi : i ∈ S
        · have hmem : i.castSucc ∈ T := mem_insert_of_mem (mem_map.2 ⟨i, hi, rfl⟩)
          have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
          simp [mergeCfg, hi, hmem, rT, hne]
        · have hnot : i.castSucc ∉ T := by
            intro hmem
            rcases mem_insert.1 hmem with h1 | h2
            · exact Fin.castSucc_ne_last i h1
            · obtain ⟨k, hk, hkeq⟩ := mem_map.1 h2
              exact hi (Fin.castSucc_injective _ hkeq ▸ hk)
          simp [mergeCfg, hi, hnot, eCompl]
    calc ∑ c : {i // i ∉ S} → ZMod d,
          V (mergeCfg S r c) a * star (V (mergeCfg S r' c) b)
        = (sc * star sc) * ∑ c : {i // i ∉ S} → ZMod d,
            ψ (Fin.snoc (mergeCfg S r c) a) * star (ψ (Fin.snoc (mergeCfg S r' c) b)) := by
            rw [mul_sum]
            refine sum_congr rfl fun c _ => by
              simp only [V, Matrix.of_apply, star_mul']; ring
      _ = (d : ℂ) * ∑ c' : {j // j ∉ T} → ZMod d,
            ψ (mergeCfg T (rT r a) c') * star (ψ (mergeCfg T (rT r' b) c')) := by
            rw [hsc_sq]
            congr 1
            exact Fintype.sum_equiv eCompl _ _ fun c => by rw [hsnoc, hsnoc]
      _ = (d : ℂ) * (if rT r a = rT r' b then ((d : ℂ) ^ T.card)⁻¹ else 0) := by
            rw [hUnif T hTlt (rT r a) (rT r' b)]
      _ = if a = b ∧ r = r' then ((d : ℂ) ^ S.card)⁻¹ else 0 := by
            have hiff : (rT r a = rT r' b) ↔ (a = b ∧ r = r') := by
              constructor
              · intro heq
                constructor
                · have := congrFun heq ⟨last, mem_insert_self last _⟩
                  simpa [rT] using this
                · funext ⟨i, hi⟩
                  have hmem : i.castSucc ∈ T := mem_insert_of_mem (mem_map.2 ⟨i, hi, rfl⟩)
                  have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
                  have := congrFun heq ⟨i.castSucc, hmem⟩
                  simpa [rT, hne] using this
              · rintro ⟨rfl, rfl⟩; rfl
            have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
            by_cases hcond : a = b ∧ r = r'
            · rcases hcond with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte]
              rw [hTcard, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
            · have hTcond : rT r a ≠ rT r' b := mt hiff.1 hcond
              simp only [hTcond, hcond, ↓reduceIte, mul_zero]
  have hV : Vᴴ * V = 1 :=
    isometry_of_isUniformMarginalIso_empty (hMargV ∅ (by simp))
  refine ⟨LinearMap.range V.mulVecLin, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (mulVec_injective_of_isometry hV),
      Module.finrank_pi, ZMod.card]
  · exact (isQuditPure_range_iff_isUniformMarginalIso hV).2 hMargV

/-- **Universal AME puncturing (`AME(2δ + 2, d) → AME(2δ + 1, d)`)**:
from *any* even-party `AME(2δ + 2, d)` state (prime or composite `d ≥ 1`, stabilizer or
nonadditive), selecting any unit codeword in the punctured `((2δ + 1, d, δ + 1))_d` MDS code
yields an `AME(2δ + 1, d)` state. -/
theorem exists_ame_pred_of_ame_even {δ d : ℕ} [NeZero d]
    (h : ∃ Q : QCode (Fin (2 * δ + 2) → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (δ + 2)) :
    ∃ Q' : QCode (Fin (2 * δ + 1) → ZMod d), finrank ℂ Q' = 1 ∧ Q'.IsQuditPure (δ + 1) := by
  obtain ⟨Q, hK, hP⟩ := exists_pure_pred_of_ame_even h
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hne : Q ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hK; omega
  obtain ⟨v, hvQ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨Submodule.span ℂ {v}, finrank_span_singleton hv0, ?_⟩
  exact hP.mono_subcode ((Submodule.span_singleton_le_iff_mem v Q).2 hvQ)

/-- Pure `((3, d, 2))_d` quantum MDS codes exist for every local dimension `d ≥ 3`. -/
theorem exists_pure_quantumMDS_three {d : ℕ} [NeZero d] (h3 : 3 ≤ d) :
    ∃ Q : QCode (Fin 3 → ZMod d), finrank ℂ Q = d ∧ Q.IsQuditPure 2 :=
  exists_pure_pred_of_ame_even (δ := 1) (exists_ame_four h3)

/-- Pure `((5, d, 3))_d` quantum MDS codes exist for every local dimension `d ≥ 1`. -/
theorem exists_pure_quantumMDS_five {d : ℕ} [NeZero d] :
    ∃ Q : QCode (Fin 5 → ZMod d), finrank ℂ Q = d ∧ Q.IsQuditPure 3 :=
  exists_pure_pred_of_ame_even (δ := 2) exists_ame_six

/-- Pure `((9, d, 5))_d` quantum MDS codes exist for every `d ≥ 3` with `d % 4 ≠ 2`. -/
theorem exists_pure_quantumMDS_nine {d : ℕ} [NeZero d] (h3 : 3 ≤ d) (hmod : d % 4 ≠ 2) :
    ∃ Q : QCode (Fin 9 → ZMod d), finrank ℂ Q = d ∧ Q.IsQuditPure 5 :=
  exists_pure_pred_of_ame_even (δ := 4) (exists_ame_ten_of_mod_four_ne_two h3 hmod)

/-- Pure `((11, d, 6))_d` quantum MDS codes exist for every `d ≥ 1` whose prime-power factors are
all at least `5`. -/
theorem exists_pure_quantumMDS_eleven {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 11 → ZMod d), finrank ℂ Q = d ∧ Q.IsQuditPure 6 :=
  exists_pure_pred_of_ame_even (δ := 5) (exists_ame_twelve_of_primePow_factors_ge_five hfac)

end UniversalPuncturing

/-! ### Universal nested-Reed–Solomon pure quantum MDS codes `((n, d^{n - 2δ}, δ + 1))_d` -/

section NestedRSQuantumMDS

/-- **Nested classical MDS to pure quantum MDS bridge**:
if `C : α → Finset (Fin n → β)` is a family of classical MDS cosets over a `d`-element alphabet
`β` with `2 * δ ≤ n` such that each `C a` has cardinality `d ^ δ`, distinct codewords within the
same `C a` agree in fewer than `δ` coordinates, and codewords from distinct `C a`, `C b` (`a ≠ b`)
agree in fewer than `n - δ` coordinates, then the uniform coset superpositions span a pure
`((n, |α|, δ + 1))_d` quantum code. -/
theorem exists_isQuditPure_of_nestedClassicalMDS {n d δ : ℕ} [NeZero d]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (hβ : Fintype.card β = d)
    (C : α → Finset (Fin n → β)) (hcard : ∀ a, #(C a) = d ^ δ) (h2δ : 2 * δ ≤ n)
    (hintra : ∀ a, ∀ c ∈ C a, ∀ c' ∈ C a, c ≠ c' → #{i : Fin n | c i = c' i} < δ)
    (hinter : ∀ a b, a ≠ b → ∀ c ∈ C a, ∀ c' ∈ C b, #{i : Fin n | c i = c' i} < n - δ) :
    ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = Fintype.card α ∧ Q.IsQuditPure (δ + 1) := by
  classical
  let e : ZMod d ≃ β := Fintype.equivOfCardEq (by rw [ZMod.card, hβ])
  let norm : ℂ := (((Real.sqrt (d : ℝ)) ^ δ : ℝ) : ℂ)⁻¹
  have hnorm_sq : norm * star norm = ((d : ℂ) ^ δ)⁻¹ := by
    dsimp only [norm]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_pow,
      Complex.ofReal_natCast]
  let liftCfg (x : Fin n → ZMod d) : Fin n → β := fun i => e (x i)
  let V : Matrix (Fin n → ZMod d) α ℂ :=
    Matrix.of fun x a => if liftCfg x ∈ C a then norm else 0
  have hMargδ : ∀ S : Finset (Fin n), S.card = δ → IsUniformMarginalIso V S := by
    intro S hScard a b r r'
    let res : {c // c ∈ C a} → ({i // i ∈ S} → β) := fun c i => c.val i.val
    have hres_inj : Injective res := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hres
      apply Subtype.ext
      by_contra hne
      have hsub : S ⊆ univ.filter (fun i : Fin n => c₁ i = c₂ i) := fun i hi =>
        mem_filter.2 ⟨mem_univ i, congrFun hres ⟨i, hi⟩⟩
      have hle : S.card ≤ #{i : Fin n | c₁ i = c₂ i} := card_le_card hsub
      have hlt := hintra a c₁ hc₁ c₂ hc₂ hne
      omega
    have hres_card : Fintype.card {c // c ∈ C a} = Fintype.card ({i // i ∈ S} → β) := by
      rw [Fintype.card_coe, hcard a, Fintype.card_fun, hβ, Fintype.card_coe, hScard]
    have hres_bij : Bijective res :=
      (Fintype.bijective_iff_injective_and_card res).2 ⟨hres_inj, hres_card⟩
    obtain ⟨⟨c₀, hc₀⟩, hc₀_res⟩ := hres_bij.2 (fun i => e (r i))
    let ext₀ : {i // i ∉ S} → ZMod d := fun i => e.symm (c₀ i.val)
    have hmerge₀ : liftCfg (mergeCfg S r ext₀) = c₀ := by
      funext i
      by_cases hi : i ∈ S
      · simp only [liftCfg, mergeCfg, hi, ↓reduceDIte]
        exact (congrFun hc₀_res ⟨i, hi⟩).symm
      · simp only [liftCfg, mergeCfg, hi, ↓reduceDIte, ext₀, e.apply_symm_apply]
    rw [sum_eq_single ext₀]
    · by_cases hab : a = b
      · subst hab
        by_cases hrr : r = r'
        · subst hrr
          simp only [V, Matrix.of_apply, hmerge₀, hc₀, ↓reduceIte, hnorm_sq, hScard, and_self]
        · have hnot : liftCfg (mergeCfg S r' ext₀) ∉ C a := by
            intro hc'
            have hne : c₀ ≠ liftCfg (mergeCfg S r' ext₀) := by
              intro heq
              apply hrr
              funext i
              have hi := congrFun heq i.val
              simp only [liftCfg, mergeCfg, i.property, ↓reduceDIte] at hi
              exact e.injective ((congrFun hc₀_res i).symm.trans hi)
            have hsub : Sᶜ ⊆ univ.filter
                (fun i : Fin n => c₀ i = liftCfg (mergeCfg S r' ext₀) i) := by
              intro i hi
              have hni : i ∉ S := mem_compl.1 hi
              refine mem_filter.2 ⟨mem_univ i, ?_⟩
              simp only [liftCfg, mergeCfg, hni, ↓reduceDIte, ext₀, e.apply_symm_apply]
            have hle : Sᶜ.card ≤ #{i : Fin n | c₀ i = liftCfg (mergeCfg S r' ext₀) i} :=
              card_le_card hsub
            have hcompl : Sᶜ.card = n - δ := by rw [card_compl, Fintype.card_fin, hScard]
            have hlt := hintra a c₀ hc₀ _ hc' hne
            omega
          simp [V, hmerge₀, hc₀, hnot, hrr]
      · have hnot : liftCfg (mergeCfg S r' ext₀) ∉ C b := by
          intro hc'
          have hsub : Sᶜ ⊆ univ.filter
              (fun i : Fin n => c₀ i = liftCfg (mergeCfg S r' ext₀) i) := by
            intro i hi
            have hni : i ∉ S := mem_compl.1 hi
            refine mem_filter.2 ⟨mem_univ i, ?_⟩
            simp only [liftCfg, mergeCfg, hni, ↓reduceDIte, ext₀, e.apply_symm_apply]
          have hle : Sᶜ.card ≤ #{i : Fin n | c₀ i = liftCfg (mergeCfg S r' ext₀) i} :=
            card_le_card hsub
          have hcompl : Sᶜ.card = n - δ := by rw [card_compl, Fintype.card_fin, hScard]
          have hlt := hinter a b hab c₀ hc₀ _ hc'
          omega
        simp [V, hmerge₀, hc₀, hnot, hab]
    · intro ext _ hext
      have hnot : liftCfg (mergeCfg S r ext) ∉ C a := by
        intro hc
        have heq_sub : (⟨liftCfg (mergeCfg S r ext), hc⟩ : {c // c ∈ C a}) = ⟨c₀, hc₀⟩ := by
          apply hres_inj
          funext i
          simp only [res, liftCfg, mergeCfg, i.property, ↓reduceDIte, congrFun hc₀_res i]
        have heq : liftCfg (mergeCfg S r ext) = c₀ := congrArg Subtype.val heq_sub
        apply hext
        funext i
        have hi := congrFun heq i.val
        simp only [liftCfg, mergeCfg, i.property, ↓reduceDIte] at hi
        exact e.injective (by simpa [ext₀] using hi)
      simp [V, hnot]
    · simp
  have hMargAll : ∀ S' : Finset (Fin n), S'.card < δ + 1 → IsUniformMarginalIso V S' := by
    intro S' hS'
    have hle : S'.card ≤ δ := Nat.lt_succ_iff.1 hS'
    have hδn : δ ≤ Fintype.card (Fin n) := by simp; omega
    obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hle hδn
    exact isUniformMarginalIso_of_subset hST (hMargδ T hTcard)
  have hV : Vᴴ * V = 1 := isometry_of_isUniformMarginalIso_empty (hMargAll ∅ (by simp))
  refine ⟨LinearMap.range V.mulVecLin, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (mulVec_injective_of_isometry hV), Module.finrank_pi]
  · exact (isQuditPure_range_iff_isUniformMarginalIso hV).2 hMargAll

/-- **Universal prime-power quantum MDS existence from nested Reed–Solomon codes**:
for every length `n`, parameter `δ` with `2 * δ ≤ n`, and prime power `q = p ^ e ≥ n`, there
exists a pure `((n, q^{n - 2δ}, δ + 1))_q` quantum MDS code saturating the quantum Singleton
bound. -/
theorem exists_pure_quantumMDS_of_primePow_ge {n δ p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h2δ : 2 * δ ≤ n) (hle : n ≤ p ^ e) [NeZero (p ^ e)] :
    ∃ Q : QCode (Fin n → ZMod (p ^ e)),
      finrank ℂ Q = (p ^ e) ^ (n - 2 * δ) ∧ Q.IsQuditPure (δ + 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  have hcardF_nat : Nat.card F = p ^ e := GaloisField.card p e he.ne'
  have hfinF : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardF_nat]; exact NeZero.ne _)
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ e := by rwa [← Nat.card_eq_fintype_card]
  let α : Fin n ↪ F :=
    (Fin.castLEEmb hle).trans (Fintype.equivFinOfCardEq hcardF).symm.toEmbedding
  let ev (f : F[X]) : Fin n → F := fun i => f.eval (α i)
  let polyLo : (Fin δ → F) → F[X] := fun u => ∑ j : Fin δ, C (u j) * X ^ j.val
  let polyHi : (Fin (n - 2 * δ) → F) → F[X] :=
    fun a => ∑ j : Fin (n - 2 * δ), C (a j) * X ^ (δ + j.val)
  have hcoeff_lo : ∀ (u : Fin δ → F) (m : ℕ),
      (polyLo u).coeff m = if h : m < δ then u ⟨m, h⟩ else 0 := fun u m => by
    have hsum : (polyLo u).coeff m = ∑ j : Fin δ, (C (u j) * X ^ j.val).coeff m := by
      simp [polyLo]
    rw [hsum]
    simp_rw [coeff_C_mul, coeff_X_pow]
    by_cases hm : m < δ
    · rw [sum_eq_single ⟨m, hm⟩]
      · simp [hm]
      · intro j _ hj
        have hne : m ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · simp
    · simp only [hm, ↓reduceDIte]
      refine sum_eq_zero fun j _ => ?_
      have hne : m ≠ j.val := by omega
      simp [hne]
  have hcoeff_hi : ∀ (a : Fin (n - 2 * δ) → F) (m : ℕ),
      (polyHi a).coeff m =
        if h : δ ≤ m ∧ m < n - δ then a ⟨m - δ, by omega⟩ else 0 := fun a m => by
    have hsum : (polyHi a).coeff m =
        ∑ j : Fin (n - 2 * δ), (C (a j) * X ^ (δ + j.val)).coeff m := by
      simp [polyHi]
    rw [hsum]
    simp_rw [coeff_C_mul, coeff_X_pow]
    by_cases hm : δ ≤ m ∧ m < n - δ
    · rw [sum_eq_single ⟨m - δ, by omega⟩]
      · have heq : m = δ + (m - δ) := by omega
        rw [← heq]
        simp [hm]
      · intro j _ hj
        have hne : m ≠ δ + j.val := fun h => hj (Fin.ext (show j.val = m - δ by omega))
        simp [hne]
      · simp
    · simp only [hm, ↓reduceDIte]
      refine sum_eq_zero fun j _ => ?_
      have hne : m ≠ δ + j.val := by omega
      simp [hne]
  have hdeg_lo : ∀ u : Fin δ → F, (polyLo u).natDegree < δ ∨ polyLo u = 0 := fun u => by
    by_cases h0 : polyLo u = 0
    · exact Or.inr h0
    · left
      by_contra hge
      push Not at hge
      have hl : (polyLo u).coeff (polyLo u).natDegree ≠ 0 := leadingCoeff_ne_zero.2 h0
      rw [hcoeff_lo] at hl
      have : ¬ (polyLo u).natDegree < δ := by omega
      simp [this] at hl
  have hdeg_sum : ∀ (a : Fin (n - 2 * δ) → F) (u : Fin δ → F),
      (polyLo u + polyHi a).natDegree < n - δ ∨ polyLo u + polyHi a = 0 := fun a u => by
    by_cases h0 : polyLo u + polyHi a = 0
    · exact Or.inr h0
    · left
      by_contra hge
      push Not at hge
      have hl : (polyLo u + polyHi a).coeff (polyLo u + polyHi a).natDegree ≠ 0 :=
        leadingCoeff_ne_zero.2 h0
      rw [coeff_add, hcoeff_lo, hcoeff_hi] at hl
      have h1 : ¬ (polyLo u + polyHi a).natDegree < δ := by omega
      have h2 : ¬ (δ ≤ (polyLo u + polyHi a).natDegree ∧
          (polyLo u + polyHi a).natDegree < n - δ) := by omega
      simp [h1, h2] at hl
  have hev_agree : ∀ (f g : F[X]) (k : ℕ), f ≠ g → (f - g).natDegree < k →
      #{i : Fin n | ev f i = ev g i} < k := by
    intro f g k hne hdeg
    have h0 : f - g ≠ 0 := sub_ne_zero.2 hne
    have hroots : #{i : Fin n | (f - g).eval (α i) = 0} ≤ (f - g).natDegree :=
      card_filter_eval_eq_zero_le_natDegree α.injective h0
    have heq_f : univ.filter (fun i : Fin n => ev f i = ev g i) =
        univ.filter (fun i : Fin n => (f - g).eval (α i) = 0) := by
      ext i; simp [ev, sub_eq_zero]
    rw [heq_f]
    omega
  have hlo_inj : ∀ a : Fin (n - 2 * δ) → F,
      Injective (fun u : Fin δ → F => ev (polyLo u + polyHi a)) := by
    intro a u₁ u₂ heq
    by_contra hne
    have hne_p : polyLo u₁ ≠ polyLo u₂ := by
      intro hp
      apply hne; funext j
      have h := congrArg (fun p => p.coeff j.val) hp
      simpa [hcoeff_lo, j.isLt] using h
    have hdiff : (polyLo u₁ + polyHi a) - (polyLo u₂ + polyHi a) = polyLo (u₁ - u₂) := by
      ext m
      simp only [coeff_sub, add_sub_add_right_eq_sub, hcoeff_lo, Pi.sub_apply]
      split_ifs <;> simp
    have hp0 : polyLo (u₁ - u₂) ≠ 0 := by
      intro h0
      apply hne_p
      have : (polyLo u₁ + polyHi a) - (polyLo u₂ + polyHi a) = 0 := hdiff.trans h0
      have := sub_eq_zero.1 this
      exact add_right_cancel this
    have hlt_deg : ((polyLo u₁ + polyHi a) - (polyLo u₂ + polyHi a)).natDegree < δ := by
      rw [hdiff]
      exact (hdeg_lo (u₁ - u₂)).resolve_right hp0
    have hlt := hev_agree _ _ δ (by intro h; exact hp0 (hdiff ▸ sub_eq_zero.2 h)) hlt_deg
    have hall : #{i : Fin n | ev (polyLo u₁ + polyHi a) i = ev (polyLo u₂ + polyHi a) i} = n := by
      have : univ.filter (fun i : Fin n => ev (polyLo u₁ + polyHi a) i =
          ev (polyLo u₂ + polyHi a) i) = univ := by
        ext i; simp [congrFun heq i]
      rw [this, card_univ, Fintype.card_fin]
    omega
  let C : (Fin (n - 2 * δ) → F) → Finset (Fin n → F) :=
    fun a => univ.image (fun u : Fin δ → F => ev (polyLo u + polyHi a))
  have hC_card : ∀ a, #(C a) = (p ^ e) ^ δ := fun a => by
    rw [card_image_of_injective _ (hlo_inj a), card_univ, Fintype.card_fun, hcardF,
      Fintype.card_fin]
  have hC_intra : ∀ a, ∀ c ∈ C a, ∀ c' ∈ C a, c ≠ c' → #{i : Fin n | c i = c' i} < δ := by
    intro a c hc c' hc' hne
    obtain ⟨u₁, _, rfl⟩ := mem_image.1 hc
    obtain ⟨u₂, _, rfl⟩ := mem_image.1 hc'
    have hdiff : (polyLo u₁ + polyHi a) - (polyLo u₂ + polyHi a) = polyLo (u₁ - u₂) := by
      ext m
      simp only [coeff_sub, add_sub_add_right_eq_sub, hcoeff_lo, Pi.sub_apply]
      split_ifs <;> simp
    have hne_p : polyLo u₁ + polyHi a ≠ polyLo u₂ + polyHi a := fun h => hne (by rw [h])
    have hp0 : polyLo (u₁ - u₂) ≠ 0 := fun h => hne_p (sub_eq_zero.1 (hdiff.trans h))
    exact hev_agree _ _ δ hne_p (hdiff ▸ (hdeg_lo (u₁ - u₂)).resolve_right hp0)
  have hC_inter : ∀ a b, a ≠ b → ∀ c ∈ C a, ∀ c' ∈ C b, #{i : Fin n | c i = c' i} < n - δ := by
    intro a b hab c hc c' hc'
    obtain ⟨u₁, _, rfl⟩ := mem_image.1 hc
    obtain ⟨u₂, _, rfl⟩ := mem_image.1 hc'
    have hdiff : (polyLo u₁ + polyHi a) - (polyLo u₂ + polyHi b) =
        polyLo (u₁ - u₂) + polyHi (a - b) := by
      ext m
      simp only [coeff_sub, coeff_add, hcoeff_lo, hcoeff_hi, Pi.sub_apply]
      split_ifs <;> ring
    have hne_p : polyLo u₁ + polyHi a ≠ polyLo u₂ + polyHi b := by
      intro hp
      apply hab; funext j
      have h := congrArg (fun p => p.coeff (δ + j.val)) hp
      have hj1 : ¬ δ + j.val < δ := by omega
      have hj2 : δ ≤ δ + j.val ∧ δ + j.val < n - δ := ⟨by omega, by omega⟩
      simp only [coeff_add, hcoeff_lo, hcoeff_hi, hj1, hj2, ↓reduceDIte, zero_add] at h
      have hsub : δ + j.val - δ = j.val := by omega
      simpa [hsub] using h
    have hp0 : polyLo (u₁ - u₂) + polyHi (a - b) ≠ 0 :=
      fun h => hne_p (sub_eq_zero.1 (hdiff.trans h))
    exact hev_agree _ _ (n - δ) hne_p (hdiff ▸ (hdeg_sum (a - b) (u₁ - u₂)).resolve_right hp0)
  obtain ⟨Q, hK, hP⟩ :=
    exists_isQuditPure_of_nestedClassicalMDS hcardF C hC_card h2δ hC_intra hC_inter
  refine ⟨Q, ?_, hP⟩
  rw [hK, Fintype.card_fun, hcardF, Fintype.card_fin]

private theorem exists_pure_quantumMDS_cast {n δ d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin n → ZMod d₁),
      finrank ℂ Q = d₁ ^ (n - 2 * δ) ∧ Q.IsQuditPure (δ + 1)) :
    ∃ Q : QCode (Fin n → ZMod d₂),
      finrank ℂ Q = d₂ ^ (n - 2 * δ) ∧ Q.IsQuditPure (δ + 1) := by
  subst h; exact hQ

/-- **Composite quantum MDS existence**: for every `n, δ` with `2 * δ ≤ n` and every `d ≥ 1` whose
prime-power factors `p ^ e ∥ d` are all at least `n`, there exists a pure
`((n, d^{n - 2δ}, δ + 1))_d` quantum MDS code. -/
theorem exists_pure_quantumMDS_of_primePow_factors_ge {n δ d : ℕ} [NeZero d]
    (h2δ : 2 * δ ≤ n) (hfac : ∀ p : ℕ, p.Prime → p ∣ d → n ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = d ^ (n - 2 * δ) ∧ Q.IsQuditPure (δ + 1) := by
  revert hfac ‹NeZero d›
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro _ hfac
    by_cases hd1 : d = 1
    · subst hd1
      -- On `ZMod 1`, the space has dimension 1 and `Q = ⊤` is pure to every distance!
      refine ⟨⊤, by simp, ?_⟩
      rw [QCode.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix]
      intro v hpos _
      exfalso
      obtain ⟨i, hi⟩ := card_pos.1 hpos
      rw [Symp.mem_support] at hi
      rcases hi with hx | hz
      · exact hx (Subsingleton.elim _ 0)
      · exact hz (Subsingleton.elim _ 0)
    · have hd2 : 2 ≤ d := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
      obtain ⟨p₀, hp₀, hp₀d⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      set e := d.factorization p₀
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp₀ (NeZero.ne d) hp₀d
      set a := p₀ ^ e
      have ha_dvd : a ∣ d := Nat.ordProj_dvd d p₀
      set b := d / a
      have hab_eq : d = a * b := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_ne : a ≠ 0 := pow_ne_zero e hp₀.ne_zero
      have hb_ne : b ≠ 0 := fun h0 => NeZero.ne d (by rw [hab_eq, h0, mul_zero])
      have : NeZero a := ⟨ha_ne⟩
      have : NeZero b := ⟨hb_ne⟩
      have ha_ge : n ≤ a := hfac p₀ hp₀ hp₀d
      have hQa : ∃ Q : QCode (Fin n → ZMod a),
          finrank ℂ Q = a ^ (n - 2 * δ) ∧ Q.IsQuditPure (δ + 1) :=
        exists_pure_quantumMDS_of_primePow_ge hp₀ he_pos h2δ ha_ge
      by_cases hb1 : b = 1
      · have hda : a = d := by rw [hab_eq, hb1, mul_one]
        exact exists_pure_quantumMDS_cast hda hQa
      · have ha_gt1 : 1 < a := one_lt_pow₀ hp₀.one_lt he_pos.ne'
        have hb_lt : b < d := by
          have hb_pos : 0 < b := Nat.pos_of_ne_zero hb_ne
          calc b = 1 * b := (one_mul b).symm
            _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
            _ = d := hab_eq.symm
        have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp₀ (NeZero.ne d)).pow_left e
        have hfb : ∀ q : ℕ, q.Prime → q ∣ b → n ≤ q ^ (b.factorization q) := by
          intro q hq hqb
          have h := hfac q hq (hab_eq ▸ dvd_mul_of_dvd_right hqb a)
          have hnota : ¬ q ∣ a := fun hqa => hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqa hqb)
          have hfa0 : a.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
          rw [hab_eq, Nat.factorization_mul ha_ne hb_ne, Finsupp.add_apply, hfa0, zero_add] at h
          exact h
        have hQb := ih b hb_lt hfb
        have hQab : ∃ Q : QCode (Fin n → ZMod (a * b)),
            finrank ℂ Q = (a * b) ^ (n - 2 * δ) ∧ Q.IsQuditPure (δ + 1) := by
          obtain ⟨Q, hK, hP⟩ := exists_isQuditPure_mul_general hQa hQb
          exact ⟨Q, by rw [hK, ← mul_pow], hP⟩
        exact exists_pure_quantumMDS_cast hab_eq.symm hQab

end NestedRSQuantumMDS

/-! ### Universal pure-code pairing theorem (Huber–Grassl 2020, Proposition 21) -/

section PureCodePairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a `K`-dimensional qudit code `C₁` (`1 ≤ K`) has `A_j(C₁) = 0` for `1 ≤ j ≤ δ`, then
its maximally mixed state `Π_{C₁} / K` has maximally mixed reduced density matrix on every subset
`S` of cardinality `|S| ≤ δ`. -/
private theorem uniformMarginal_projMatrix_of_quditWeightCoeff_zero
    {d₁ K δ : ℕ} [NeZero d₁] (hKpos : 1 ≤ K)
    {C₁ : QCode (ι → ZMod d₁)} (hK₁ : finrank ℂ C₁ = K)
    (hA₁ : ∀ j : ℕ, 1 ≤ j → j ≤ δ → C₁.quditWeightCoeff j = 0)
    {U₁ : Matrix (ι → ZMod d₁) (Fin K) ℂ} (hproj₁ : C₁.projMatrix = U₁ * U₁ᴴ)
    (S : Finset ι) (hS : S.card < δ + 1)
    (r₁ r₁' : {i // i ∈ S} → ZMod d₁) :
    (K : ℂ)⁻¹ * ∑ a : Fin K, ∑ c₁ : {i // i ∉ S} → ZMod d₁,
      U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) a) =
    if r₁ = r₁' then ((d₁ : ℂ) ^ S.card)⁻¹ else 0 := by
  let M : Matrix ({i // i ∈ S} → ZMod d₁) ({i // i ∈ S} → ZMod d₁) ℂ :=
    Matrix.of fun r₁ r₁' =>
      (K : ℂ)⁻¹ * ∑ c₁ : {i // i ∉ S} → ZMod d₁,
        C₁.projMatrix (mergeCfg S r₁ c₁) (mergeCfg S r₁' c₁)
  have hM_entry : ∀ r₁ r₁', M r₁ r₁' =
      (K : ℂ)⁻¹ * ∑ a : Fin K, ∑ c₁ : {i // i ∉ S} → ZMod d₁,
        U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) a) := fun r₁ r₁' => by
    simp only [M, Matrix.of_apply, hproj₁, Matrix.mul_apply, conjTranspose_apply]
    rw [sum_comm]
  have hHerm : Mᴴ = M := by
    ext r₁ r₁'
    simp only [conjTranspose_apply, M, Matrix.of_apply, star_mul', star_inv₀,
      Complex.star_def, Complex.conj_natCast, star_sum]
    congr 1
    refine sum_congr rfl fun c₁ _ => ?_
    have hH := congrFun (congrFun (Submodule.conjTranspose_projMatrix C₁)
      (mergeCfg S r₁ c₁)) (mergeCfg S r₁' c₁)
    simpa [conjTranspose_apply] using hH
  have htr0 : M.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, M, Matrix.of_apply, ← mul_sum]
    rw [← Fintype.sum_prod_type (f := fun p : ({i // i ∈ S} → ZMod d₁) ×
      ({i // i ∉ S} → ZMod d₁) =>
        C₁.projMatrix (mergeCfg S p.fst p.snd) (mergeCfg S p.fst p.snd))]
    rw [← Fintype.sum_equiv (splitCfgEquiv S)
      (fun x => C₁.projMatrix x x)
      (fun p => C₁.projMatrix (mergeCfg S p.fst p.snd) (mergeCfg S p.fst p.snd))
      (fun x => by
        have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
          (splitCfgEquiv S).left_inv x
        rw [hx])]
    change (K : ℂ)⁻¹ * C₁.projMatrix.trace = 1
    rw [Submodule.trace_projMatrix, hK₁]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))
  have htr_sigma : ∀ u : Symp {i // i ∈ S} (ZMod d₁), u ≠ 0 →
      ((QuditPauli.sigma u)ᴴ * M).trace = 0 := fun u hu => by
    let v : Symp ι (ZMod d₁) :=
      Symp.mk
        (fun i => if h : i ∈ S then Symp.x u ⟨i, h⟩ else 0)
        (fun i => if h : i ∈ S then Symp.z u ⟨i, h⟩ else 0)
    have hv_supp : Symp.support v ⊆ S := by
      intro i hi
      by_contra hiS
      rw [Symp.mem_support] at hi
      simp [v, hiS] at hi
    have hv_ne : v ≠ 0 := by
      intro hv0; apply hu
      refine Symp.ext_xz ?_ ?_
      · funext ⟨i, hi⟩
        have := congrFun (congrArg Symp.x hv0) i
        simpa [v, hi] using this
      · funext ⟨i, hi⟩
        have := congrFun (congrArg Symp.z hv0) i
        simpa [v, hi] using this
    have hpos : 1 ≤ Symp.weight v := by
      rw [Symp.weight, Nat.one_le_iff_ne_zero, card_ne_zero]
      by_contra hmt; rw [not_nonempty_iff_eq_empty] at hmt
      apply hv_ne
      refine Symp.ext_xz ?_ ?_ <;> funext i
      · by_contra hx
        have : i ∈ Symp.support v := Symp.mem_support.2 (Or.inl hx)
        rw [hmt] at this; exact notMem_empty i this
      · by_contra hz
        have : i ∈ Symp.support v := Symp.mem_support.2 (Or.inr hz)
        rw [hmt] at this; exact notMem_empty i this
    have hleδ : Symp.weight v ≤ δ :=
      Nat.lt_succ_iff.1 (lt_of_le_of_lt (card_le_card hv_supp) hS)
    have hAv : C₁.quditWeightCoeff (Symp.weight v) = 0 := hA₁ (Symp.weight v) hpos hleδ
    have htrv0 : (QuditPauli.sigma v * C₁.projMatrix).trace = 0 := by
      rw [QCode.quditWeightCoeff, hK₁] at hAv
      have hK2_ne : ((K : ℝ) ^ 2)⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 (by omega)))
      have hsum0 : ∑ w : Symp ι (ZMod d₁) with Symp.weight w = Symp.weight v,
          Complex.normSq (QuditPauli.sigma w * C₁.projMatrix).trace = 0 :=
        (mul_eq_zero.1 hAv).resolve_left hK2_ne
      have hterm0 := (sum_eq_zero_iff_of_nonneg fun w _ => Complex.normSq_nonneg _).1 hsum0
        v (mem_filter.2 ⟨mem_univ v, rfl⟩)
      exact Complex.normSq_eq_zero.1 hterm0
    have htr_eq : (QuditPauli.sigma u * M).trace =
        (K : ℂ)⁻¹ * (QuditPauli.sigma v * C₁.projMatrix).trace := by
      have hv_tr : (QuditPauli.sigma v * C₁.projMatrix).trace =
          ∑ s : ι → ZMod d₁, QuditPauli.phaseChar d₁ (Symp.z v ⬝ᵥ s) *
            C₁.projMatrix s (s + Symp.x v) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        have happly : ∀ t, QuditPauli.sigma v t s =
            if t = s + Symp.x v then QuditPauli.phaseChar d₁ (Symp.z v ⬝ᵥ s) else 0 :=
          fun t => by simp [QuditPauli.sigma, QuditPauli.toMatrix_apply, GenPauli.ofSymp]
        simp_rw [happly]
        rw [sum_eq_single (s + Symp.x v) (fun t _ ht => by simp [ht]) (by simp)]
        simp
      rw [hv_tr, Fintype.sum_equiv (splitCfgEquiv S)
        _ (fun p => QuditPauli.phaseChar d₁ (Symp.z v ⬝ᵥ mergeCfg S p.fst p.snd) *
          C₁.projMatrix (mergeCfg S p.fst p.snd) (mergeCfg S p.fst p.snd + Symp.x v))
        (fun x => by
          have hx : mergeCfg S (splitCfgEquiv S x).fst (splitCfgEquiv S x).snd = x :=
            (splitCfgEquiv S).left_inv x
          rw [hx]), Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, Matrix.of_apply]
      have happly : ∀ r r', QuditPauli.sigma u r r' =
          if r = r' + Symp.x u then QuditPauli.phaseChar d₁ (Symp.z u ⬝ᵥ r') else 0 :=
        fun r r' => by simp [QuditPauli.sigma, QuditPauli.toMatrix_apply, GenPauli.ofSymp]
      simp_rw [happly]
      rw [sum_comm, mul_sum]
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
    rw [hconj_tr, htr_eq, htrv0, mul_zero, star_zero]
  have hM_eq : M = ((d₁ : ℂ) ^ S.card)⁻¹ • (1 : Matrix _ _ ℂ) := by
    have hexp := QuditPauli.eq_sum_trace_smul_sigma M
    rw [sum_eq_single (0 : Symp {i // i ∈ S} (ZMod d₁))] at hexp
    · rw [QuditPauli.sigma_zero, conjTranspose_one, Matrix.one_mul, htr0, mul_one,
        Fintype.card_coe] at hexp
      exact hexp
    · intro u _ hu; rw [htr_sigma u hu, mul_zero, zero_smul]
    · simp
  rw [← hM_entry r₁ r₁']
  have h := congrFun (congrFun hM_eq r₁) r₁'
  simpa [Matrix.smul_apply, Matrix.one_apply] using h

/-- **Universal pure-code pairing theorem** (Huber–Grassl, *Quantum* **4**, 284 (2020),
Proposition 21): if `C₁` is a `K`-dimensional qudit code on `ι → ZMod d₁` (`1 ≤ K`) whose
Shor–Laflamme weight enumerator vanishes on `1 ≤ j ≤ δ` (`∀ j, 1 ≤ j → j ≤ δ → A_j(C₁) = 0`,
equivalently its maximally mixed state `Π_{C₁} / K` is `δ`-uniform), and `C₂` is a pure
`((n, K', δ + 1))_{d₂}` code with `K ≤ K'`, then pairing an orthonormal basis of `C₁` with `K`
orthonormal codewords of `C₂` yields an `AME(n, d₁ * d₂)` state (pure `((n, 1, δ + 1))_{d₁ * d₂}`).
-/
theorem exists_ame_mul_of_weightCoeff_zero_and_pure {d₁ d₂ K δ : ℕ} [NeZero d₁] [NeZero d₂]
    (hKpos : 1 ≤ K)
    {C₁ : QCode (ι → ZMod d₁)} (hK₁ : finrank ℂ C₁ = K)
    (hA₁ : ∀ j : ℕ, 1 ≤ j → j ≤ δ → C₁.quditWeightCoeff j = 0)
    {C₂ : QCode (ι → ZMod d₂)} (hK₂ : K ≤ finrank ℂ C₂) (hP₂ : C₂.IsQuditPure (δ + 1)) :
    ∃ Q : QCode (ι → ZMod (d₁ * d₂)), finrank ℂ Q = 1 ∧ Q.IsQuditPure (δ + 1) := by
  have : NeZero (d₁ * d₂) := ⟨mul_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  obtain ⟨V₁, hV₁, hR₁⟩ := C₁.exists_isometry_range_eq
  obtain ⟨V₂full, hV₂full, hR₂⟩ := C₂.exists_isometry_range_eq
  -- Slice the first `K` orthonormal columns of `V₂full` and reindex `V₁` by `Fin K`.
  let U₁ : Matrix (ι → ZMod d₁) (Fin K) ℂ :=
    Matrix.of fun x a => V₁ x ⟨a.val, by omega⟩
  let U₂ : Matrix (ι → ZMod d₂) (Fin K) ℂ :=
    Matrix.of fun x a => V₂full x ⟨a.val, by omega⟩
  have hU₁ : U₁ᴴ * U₁ = 1 := by
    ext b a
    have h := congrFun (congrFun hV₁ ⟨b.val, by omega⟩) ⟨a.val, by omega⟩
    simpa [Matrix.mul_apply, conjTranspose_apply, U₁, Matrix.one_apply, Fin.ext_iff] using h
  have hU₂ : U₂ᴴ * U₂ = 1 := by
    ext b a
    have h := congrFun (congrFun hV₂full ⟨b.val, by omega⟩) ⟨a.val, by omega⟩
    simpa [Matrix.mul_apply, conjTranspose_apply, U₂, Matrix.one_apply, Fin.ext_iff] using h
  have hproj₁ : C₁.projMatrix = U₁ * U₁ᴴ := by
    have hU₁R : LinearMap.range U₁.mulVecLin = C₁ := by
      rw [← hR₁]
      ext y
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨fun i => c ⟨i.val, by omega⟩, ?_⟩
        funext x
        simp only [mulVec, dotProduct, U₁, Matrix.of_apply]
        exact sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      · rintro ⟨c, rfl⟩
        refine ⟨fun a => c ⟨a.val, by omega⟩, ?_⟩
        funext x
        simp only [mulVec, dotProduct, U₁, Matrix.of_apply]
        exact sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    exact Submodule.projMatrix_eq_mul_conjTranspose hU₁ hU₁R
  have hP₂sub : QCode.IsQuditPure (LinearMap.range U₂.mulVecLin : QCode (ι → ZMod d₂)) (δ + 1) := by
    refine hP₂.mono_subcode ?_
    rw [← hR₂]
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i => if h : i.val < K then c ⟨i.val, h⟩ else 0, ?_⟩
    funext x
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, U₂, Matrix.of_apply]
    symm
    rw [← sum_subset (subset_univ (univ.filter (fun i : Fin (finrank ℂ C₂) => i.val < K)))
      (fun i _ hi => by
        have hnot : ¬ i.val < K := by simpa using hi
        simp [hnot])]
    exact sum_bij (fun a _ => ⟨a.val, by omega⟩)
      (fun a _ => mem_filter.2 ⟨mem_univ _, a.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (mem_filter.1 hi).2⟩, mem_univ _, Fin.ext rfl⟩)
      (fun a _ => by simp [a.isLt])
  have hMarg₂ : ∀ S : Finset ι, S.card < δ + 1 → IsUniformMarginalIso U₂ S :=
    (isQuditPure_range_iff_isUniformMarginalIso hU₂).1 hP₂sub
  have hMarg₁_mix :=
    uniformMarginal_projMatrix_of_quditWeightCoeff_zero hKpos hK₁ hA₁ hproj₁
  -- Assemble the paired state `|Ψ⟩ = K^{-1/2} ∑_a |e_a⟩ ⊗ |f_a⟩`.
  let e : ZMod (d₁ * d₂) ≃ ZMod d₁ × ZMod d₂ :=
    Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_prod])
  let normK : ℂ := ((Real.sqrt (K : ℝ) : ℝ) : ℂ)⁻¹
  have hnormK_sq : normK * star normK = (K : ℂ)⁻¹ := by
    dsimp only [normK]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
  let ψ : (ι → ZMod (d₁ * d₂)) → ℂ := fun x =>
    normK * ∑ a : Fin K, U₁ (fun i => (e (x i)).fst) a * U₂ (fun i => (e (x i)).snd) a
  have hUnif : ∀ S : Finset ι, S.card < δ + 1 → IsUniformMarginal ψ S := by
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
    have hsplit : ∀ (r : {i // i ∈ S} → ZMod (d₁ * d₂)) (c : {i // i ∉ S} → ZMod (d₁ * d₂)),
        (fun i => (e (mergeCfg S r c i)).fst) = mergeCfg S (fun i => (e (r i)).fst) (eC c).fst ∧
        (fun i => (e (mergeCfg S r c i)).snd) = mergeCfg S (fun i => (e (r i)).snd) (eC c).snd :=
      fun r c => ⟨by funext i; simp only [mergeCfg, eC]; split_ifs <;> rfl,
                  by funext i; simp only [mergeCfg, eC]; split_ifs <;> rfl⟩
    have hstep1 :
        (∑ c : {i // i ∉ S} → ZMod (d₁ * d₂),
          ψ (mergeCfg S r c) * star (ψ (mergeCfg S r' c))) =
        (K : ℂ)⁻¹ * ∑ a : Fin K, ∑ b : Fin K,
          (∑ c₁ : {i // i ∉ S} → ZMod d₁,
            U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
          (∑ c₂ : {i // i ∉ S} → ZMod d₂,
            U₂ (mergeCfg S r₂ c₂) a * star (U₂ (mergeCfg S r₂' c₂) b)) := by
      rw [Fintype.sum_equiv eC _ (fun p =>
        (normK * star normK) * ∑ a : Fin K, ∑ b : Fin K,
          (U₁ (mergeCfg S r₁ p.fst) a * star (U₁ (mergeCfg S r₁' p.fst) b)) *
          (U₂ (mergeCfg S r₂ p.snd) a * star (U₂ (mergeCfg S r₂' p.snd) b)))
        (fun c => by
          obtain ⟨hf1, hs1⟩ := hsplit r c
          obtain ⟨hf2, hs2⟩ := hsplit r' c
          change (normK * ∑ a : Fin K, U₁ (fun i => (e (mergeCfg S r c i)).fst) a *
              U₂ (fun i => (e (mergeCfg S r c i)).snd) a) *
              star (normK * ∑ b : Fin K, U₁ (fun i => (e (mergeCfg S r' c i)).fst) b *
                U₂ (fun i => (e (mergeCfg S r' c i)).snd) b) = _
          rw [hf1, hs1, hf2, hs2, star_mul', star_sum]
          simp_rw [star_mul']
          have hpull : (normK * ∑ a : Fin K, U₁ (mergeCfg S r₁ (eC c).fst) a *
              U₂ (mergeCfg S r₂ (eC c).snd) a) *
              (star normK * ∑ b : Fin K, star (U₁ (mergeCfg S r₁' (eC c).fst) b) *
                star (U₂ (mergeCfg S r₂' (eC c).snd) b)) =
              (normK * star normK) * ((∑ a : Fin K, U₁ (mergeCfg S r₁ (eC c).fst) a *
                U₂ (mergeCfg S r₂ (eC c).snd) a) *
                (∑ b : Fin K, star (U₁ (mergeCfg S r₁' (eC c).fst) b) *
                  star (U₂ (mergeCfg S r₂' (eC c).snd) b))) := by ring
          rw [hpull]
          congr 1
          rw [sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b _ => by ring)]
      rw [hnormK_sq, ← mul_sum, Fintype.sum_prod_type]
      congr 1
      -- Swap `∑ c₁, ∑ c₂` inside `∑ a, ∑ b`.
      calc ∑ c₁, ∑ c₂, ∑ a : Fin K, ∑ b : Fin K,
            (U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
            (U₂ (mergeCfg S r₂ c₂) a * star (U₂ (mergeCfg S r₂' c₂) b))
          = ∑ c₁, ∑ a : Fin K, ∑ c₂, ∑ b : Fin K,
            (U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
            (U₂ (mergeCfg S r₂ c₂) a * star (U₂ (mergeCfg S r₂' c₂) b)) :=
              sum_congr rfl fun _ _ => sum_comm
        _ = ∑ a : Fin K, ∑ c₁, ∑ c₂, ∑ b : Fin K,
            (U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
            (U₂ (mergeCfg S r₂ c₂) a * star (U₂ (mergeCfg S r₂' c₂) b)) := sum_comm
        _ = ∑ a : Fin K, ∑ c₁, ∑ b : Fin K, ∑ c₂,
            (U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
            (U₂ (mergeCfg S r₂ c₂) a * star (U₂ (mergeCfg S r₂' c₂) b)) :=
              sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ a : Fin K, ∑ b : Fin K, ∑ c₁, ∑ c₂,
            (U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
            (U₂ (mergeCfg S r₂ c₂) a * star (U₂ (mergeCfg S r₂' c₂) b)) :=
              sum_congr rfl fun _ _ => sum_comm
        _ = ∑ a : Fin K, ∑ b : Fin K,
            (∑ c₁, U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
            (∑ c₂, U₂ (mergeCfg S r₂ c₂) a * star (U₂ (mergeCfg S r₂' c₂) b)) := by
              refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
              rw [sum_mul]
              exact sum_congr rfl fun c₁ _ => (mul_sum ..).symm
    rw [hstep1]
    simp_rw [hMarg₂ S hS _ _ r₂ r₂']
    have hdiag : (∑ a : Fin K, ∑ b : Fin K,
        (∑ c₁ : {i // i ∉ S} → ZMod d₁,
          U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) b)) *
        (if a = b ∧ r₂ = r₂' then ((d₂ : ℂ) ^ S.card)⁻¹ else 0)) =
        (if r₂ = r₂' then ((d₂ : ℂ) ^ S.card)⁻¹ else 0) *
          (∑ a : Fin K, ∑ c₁ : {i // i ∉ S} → ZMod d₁,
            U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) a)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · by_cases hr2 : r₂ = r₂'
        · simp only [hr2, and_self, ↓reduceIte, mul_comm]
        · simp only [hr2, and_false, ↓reduceIte, mul_zero, zero_mul]
      · intro b _ hba
        simp only [hba.symm, false_and, ↓reduceIte, mul_zero]
      · simp
    rw [hdiag]
    have hrew : (K : ℂ)⁻¹ * ((if r₂ = r₂' then ((d₂ : ℂ) ^ S.card)⁻¹ else 0) *
        ∑ a : Fin K, ∑ c₁ : {i // i ∉ S} → ZMod d₁,
          U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) a)) =
        (if r₂ = r₂' then ((d₂ : ℂ) ^ S.card)⁻¹ else 0) *
        ((K : ℂ)⁻¹ * ∑ a : Fin K, ∑ c₁ : {i // i ∉ S} → ZMod d₁,
          U₁ (mergeCfg S r₁ c₁) a * star (U₁ (mergeCfg S r₁' c₁) a)) := by ring
    rw [hrew, hMarg₁_mix S hS r₁ r₁']
    have hrr_iff : (r = r') ↔ (r₁ = r₁' ∧ r₂ = r₂') := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext i
        apply e.injective
        exact Prod.ext (congrFun h1 i) (congrFun h2 i)
    by_cases h1 : r₁ = r₁' <;> by_cases h2 : r₂ = r₂'
    · have hrr : r = r' := hrr_iff.2 ⟨h1, h2⟩
      simp only [h1, h2, hrr, ↓reduceIte, Nat.cast_mul, mul_pow, mul_inv, mul_comm]
    · have hrr : r ≠ r' := fun h => h2 (hrr_iff.1 h).2
      simp only [h1, h2, hrr, ↓reduceIte, zero_mul]
    · have hrr : r ≠ r' := fun h => h1 (hrr_iff.1 h).1
      simp only [h1, h2, hrr, ↓reduceIte, mul_zero]
    · have hrr : r ≠ r' := fun h => h1 (hrr_iff.1 h).1
      simp only [h1, h2, hrr, ↓reduceIte, mul_zero]
  have hnorm1 : star ψ ⬝ᵥ ψ = 1 := norm_eq_one_of_isUniformMarginal (hUnif ∅ (by simp))
  have hne : ψ ≠ 0 := fun h0 => by simp [h0] at hnorm1
  refine ⟨Submodule.span ℂ {ψ}, finrank_span_singleton hne, ?_⟩
  exact (isQuditPure_span_singleton_iff_isUniformMarginal hnorm1).2 hUnif

/-- For every qubit code `Q : QCode (ι → F2)` (since `F2 = ZMod 2`), the `ZMod 2`-qudit weight
enumerator `quditWeightCoeff` equals the qubit weight enumerator `weightCoeff`. -/
theorem quditWeightCoeff_eq_weightCoeff (Q : QCode (ι → F2)) (j : ℕ) :
    Q.quditWeightCoeff j = Q.weightCoeff j := by
  unfold QCode.quditWeightCoeff QCode.weightCoeff
  refine congrArg (((finrank ℂ Q : ℝ) ^ 2)⁻¹ * ·) (sum_congr rfl fun v _ => ?_)
  have htr : (Pauli.sigma v * Q.projMatrix).trace =
      Pauli.phaseChar (Pauli.numY v : ZMod 4) *
        (QuditPauli.sigma (d := 2) v * Q.projMatrix).trace := by
    rw [pauli_sigma_eq_smul_quditSigma v, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr, map_mul]
  have hnorm : Complex.normSq (Pauli.phaseChar (Pauli.numY v : ZMod 4)) = 1 := by
    rw [Pauli.phaseChar_apply, map_pow, Complex.normSq_I, one_pow]
  rw [hnorm, one_mul]

end PureCodePairing

/-! ### Application: `AME(11, 2q)` (`d ≡ 2 mod 4`) from `[[11, 1, 5]]₂` and `((11, q, 6))_q` -/

section AMEElevenPairing

/-- **`AME(11, 2q)` for every `q ≥ 1` whose prime-power factors are all at least `5`**:
pairs the extremal `[[11, 1, 5]]₂` dodecacode (`Zoo.Dodecacode1115.code`, whose weight enumerator
satisfies `A₁ = A₂ = A₃ = A₄ = A₅ = 0` by Rains's Theorem 15) with the punctured
`((11, q, 6))_q` quantum MDS code (`exists_pure_quantumMDS_eleven`). In particular, this yields
`AME(11, 10)`, `AME(11, 14)`, `AME(11, 18)`, `AME(11, 22)`, `AME(11, 26)`, and every
`AME(11, d)` with `d ≡ 2 (mod 4)` whose odd prime-power factors are all `≥ 5`. -/
theorem exists_ame_eleven_two_mul_of_primePow_factors_ge_five {q : ℕ} [NeZero q]
    (h2q : 2 ≤ q)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ q → 5 ≤ p ^ (q.factorization p)) :
    haveI : NeZero (2 * q) := ⟨mul_ne_zero (by decide) (NeZero.ne q)⟩
    ∃ Q : QCode (Fin 11 → ZMod (2 * q)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  have : NeZero (2 * q) := ⟨mul_ne_zero (by decide) (NeZero.ne q)⟩
  let C₁ : QCode (Fin 11 → F2) := Zoo.Dodecacode1115.code.codeSpace
  have hK₁ : finrank ℂ C₁ = 2 := by
    rw [Zoo.Dodecacode1115.code.finrank_codeSpace, Zoo.Dodecacode1115.numLogical_code, pow_one]
  have hd5 : C₁.DistGE 5 :=
    StabCode.distGE_codeSpace_iff.2
      (StabCode.le_distance_iff.1 (by rw [Zoo.Dodecacode1115.distance_code]; rfl))
  have hrains := QCode.isPure_and_even_of_card_eq_six_mul_sub_one (Q := C₁) 2 (by omega)
    (by simp) (by omega) hd5
  have hA₁ : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → C₁.quditWeightCoeff j = 0 := by
    intro j hj1 hj5
    rw [quditWeightCoeff_eq_weightCoeff]
    by_cases hj5eq : j = 5
    · subst hj5eq
      exact hrains.2.2.1 5 (by decide)
    · have hlt : j < 5 := by omega
      have hB0 : C₁.dualWeightCoeff j = 0 := (C₁.isPure_iff_dualWeightCoeff.1 hrains.2.1) j
        (by omega) hlt
      exact le_antisymm (hB0 ▸ C₁.weightCoeff_le_dualWeightCoeff j) (C₁.weightCoeff_nonneg j)
  obtain ⟨C₂, hK₂, hP₂⟩ := exists_pure_quantumMDS_eleven hfac
  exact exists_ame_mul_of_weightCoeff_zero_and_pure (d₁ := 2) (d₂ := q) (K := 2) (δ := 5)
    (by omega) hK₁ hA₁ (by omega) hP₂

/-- **`AME(11, d)` for every `d ≥ 4` whose odd prime-power factors are all at least `5`**:
unifies `exists_ame_eleven_of_primePow_factors_ge_four` (covering all odd `d` and all `4 ∣ d`) with
`exists_ame_eleven_two_mul_of_primePow_factors_ge_five` (covering `d ≡ 2 (mod 4)` via
`[[11, 1, 5]]₂` pairing). -/
theorem exists_ame_eleven_of_odd_primePow_factors_ge_five {d : ℕ} [NeZero d] (h4 : 4 ≤ d)
    (hfac : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ d → 5 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 11 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  by_cases hmod : d % 4 = 2
  · set q := d / 2
    have hd_eq : d = 2 * q := by omega
    have hq_odd : Odd q := by rw [Nat.odd_iff]; omega
    have hq_ge2 : 2 ≤ q := by omega
    have hq_ne : q ≠ 0 := by omega
    have : NeZero q := ⟨hq_ne⟩
    have : NeZero (2 * q) := ⟨mul_ne_zero (by decide) hq_ne⟩
    have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.2 hq_odd
    have hqfac : ∀ p : ℕ, p.Prime → p ∣ q → 5 ≤ p ^ (q.factorization p) := by
      intro p hp hpq
      have hp2 : p ≠ 2 := fun h2 => by
        subst h2; exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpq)
      have h := hfac p hp hp2 (hd_eq ▸ dvd_mul_of_dvd_right hpq 2)
      have h20 : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
        (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2))
      rw [hd_eq, Nat.factorization_mul (by decide) hq_ne, Finsupp.add_apply, h20, zero_add] at h
      exact h
    exact exists_ame_cast (n := 11) hd_eq.symm
      (exists_ame_eleven_two_mul_of_primePow_factors_ge_five hq_ge2 hqfac)
  · refine exists_ame_eleven_of_primePow_factors_ge_four fun p hp hpd => ?_
    by_cases hp2 : p = 2
    · subst hp2
      have h4d : 4 ∣ d := by
        have h2d : 2 ∣ d := hpd
        omega
      have he2 : 2 ≤ d.factorization 2 := by
        have h22 : 2 ^ 2 ∣ d := by simpa using h4d
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne d)).1 h22
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) he2)
    · exact le_trans (by omega) (hfac p hp hp2 hpd)

end AMEElevenPairing

/-! ### Application: `AME(9, d)` for every `d ≠ 2, 6` via cyclic `[[9, 2]]₂` pairing -/

section AMENinePairing

/-- Boolean base `X`-vector of the 7-generator cyclic `[[9, 2]]₂` stabilizer code
`[Y, Z, I, I, Z, Y, Z, X, Z]` (`A₁ = A₂ = A₃ = A₄ = 0`, weight distribution
`{5: 18, 6: 36, 7: 36, 8: 27, 9: 10}`). -/
private def gx9b : Fin 9 → Bool := ![true, false, false, false, false, true, false, true, false]

/-- Boolean base `Z`-vector of the 7-generator cyclic `[[9, 2]]₂` stabilizer code. -/
private def gz9b : Fin 9 → Bool := ![true, true, false, false, true, true, true, false, true]

/-- Boolean `F2`-combination of the 7 cyclic shifts of `g` at coordinate `i`. -/
private def comb9b (b0 b1 b2 b3 b4 b5 b6 : Bool) (g : Fin 9 → Bool) (i : Fin 9) : Bool :=
  xor (b0 && g i) (xor (b1 && g (i + 1)) (xor (b2 && g (i + 2))
    (xor (b3 && g (i + 3)) (xor (b4 && g (i + 4))
      (xor (b5 && g (i + 5)) (b6 && g (i + 6)))))))

private theorem comb9b_minWeight : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    (b0 || b1 || b2 || b3 || b4 || b5 || b6) = true →
    5 ≤ ((List.finRange 9).countP fun i =>
      comb9b b0 b1 b2 b3 b4 b5 b6 gx9b i || comb9b b0 b1 b2 b3 b4 b5 b6 gz9b i) := by
  decide

/-- The 7 cyclic shifts generating the isotropic `7`-dimensional subspace of `Symp (Fin 9) F2`. -/
private def gen9 (k : Fin 7) : Symp (Fin 9) F2 :=
  Symp.mk
    (fun i => F2.ofBool (gx9b (i + Fin.castLE (by omega) k)))
    (fun i => F2.ofBool (gz9b (i + Fin.castLE (by omega) k)))

/-- Linear encoding `(Fin 7 → F2) →ₗ[F2] Symp (Fin 9) F2` of the 7 cyclic generators. -/
private def genMap9 : (Fin 7 → F2) →ₗ[F2] Symp (Fin 9) F2 where
  toFun c := ∑ k : Fin 7, c k • gen9 k
  map_add' c₁ c₂ := by simp [add_smul, sum_add_distrib]
  map_smul' r c := by simp [smul_sum, mul_smul]

private theorem gen9_isotropic : ∀ a b : Fin 7, Symp.form (gen9 a) (gen9 b) = 0 := by decide

private theorem ofBool_xor_eq_add (a b : Bool) :
    F2.ofBool (xor a b) = F2.ofBool a + F2.ofBool b := by
  cases a <;> cases b <;> decide

private theorem ofBool_and_eq_mul (a b : Bool) :
    F2.ofBool (a && b) = F2.ofBool a * F2.ofBool b := by
  cases a <;> cases b <;> decide

private theorem f2_eq_ofBool (x : F2) : x = F2.ofBool (decide (x = 1)) := by
  fin_cases x <;> rfl

private theorem f2_eq_zero_or_one : ∀ x : F2, x = 0 ∨ x = 1 := by decide

private theorem genMap9_minWeight (c : Fin 7 → F2) (hc : c ≠ 0) :
    5 ≤ Symp.weight (genMap9 c) := by
  let b0 := decide (c 0 = 1)
  let b1 := decide (c 1 = 1)
  let b2 := decide (c 2 = 1)
  let b3 := decide (c 3 = 1)
  let b4 := decide (c 4 = 1)
  let b5 := decide (c 5 = 1)
  let b6 := decide (c 6 = 1)
  have hnz : (b0 || b1 || b2 || b3 || b4 || b5 || b6) = true := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    have hk1 : c k = 1 := (f2_eq_zero_or_one (c k)).resolve_left hk
    fin_cases k
    · simp [b0, show c 0 = 1 from hk1]
    · simp [b1, show c 1 = 1 from hk1]
    · simp [b2, show c 2 = 1 from hk1]
    · simp [b3, show c 3 = 1 from hk1]
    · simp [b4, show c 4 = 1 from hk1]
    · simp [b5, show c 5 = 1 from hk1]
    · simp [b6, show c 6 = 1 from hk1]
  have hx : ∀ i : Fin 9,
      genMap9 c (Sum.inl i) = F2.ofBool (comb9b b0 b1 b2 b3 b4 b5 b6 gx9b i) := fun i => by
    simp only [comb9b, ofBool_xor_eq_add, ofBool_and_eq_mul, genMap9, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.sum_univ_seven, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      gen9, Symp.mk, Sum.elim_inl]
    simp only [b0, b1, b2, b3, b4, b5, b6, ← f2_eq_ofBool]
    have h0 : (i + Fin.castLE (by omega) (0 : Fin 7) : Fin 9) = i := by simp
    have h1 : (i + Fin.castLE (by omega) (1 : Fin 7) : Fin 9) = i + 1 := rfl
    have h2 : (i + Fin.castLE (by omega) (2 : Fin 7) : Fin 9) = i + 2 := rfl
    have h3 : (i + Fin.castLE (by omega) (3 : Fin 7) : Fin 9) = i + 3 := rfl
    have h4 : (i + Fin.castLE (by omega) (4 : Fin 7) : Fin 9) = i + 4 := rfl
    have h5 : (i + Fin.castLE (by omega) (5 : Fin 7) : Fin 9) = i + 5 := rfl
    have h6 : (i + Fin.castLE (by omega) (6 : Fin 7) : Fin 9) = i + 6 := rfl
    rw [h0, h1, h2, h3, h4, h5, h6]
    ring
  have hz : ∀ i : Fin 9,
      genMap9 c (Sum.inr i) = F2.ofBool (comb9b b0 b1 b2 b3 b4 b5 b6 gz9b i) := fun i => by
    simp only [comb9b, ofBool_xor_eq_add, ofBool_and_eq_mul, genMap9, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.sum_univ_seven, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      gen9, Symp.mk, Sum.elim_inr]
    simp only [b0, b1, b2, b3, b4, b5, b6, ← f2_eq_ofBool]
    have h0 : (i + Fin.castLE (by omega) (0 : Fin 7) : Fin 9) = i := by simp
    have h1 : (i + Fin.castLE (by omega) (1 : Fin 7) : Fin 9) = i + 1 := rfl
    have h2 : (i + Fin.castLE (by omega) (2 : Fin 7) : Fin 9) = i + 2 := rfl
    have h3 : (i + Fin.castLE (by omega) (3 : Fin 7) : Fin 9) = i + 3 := rfl
    have h4 : (i + Fin.castLE (by omega) (4 : Fin 7) : Fin 9) = i + 4 := rfl
    have h5 : (i + Fin.castLE (by omega) (5 : Fin 7) : Fin 9) = i + 5 := rfl
    have h6 : (i + Fin.castLE (by omega) (6 : Fin 7) : Fin 9) = i + 6 := rfl
    rw [h0, h1, h2, h3, h4, h5, h6]
    ring
  have hwt_eq : Symp.weight (genMap9 c) =
      (List.finRange 9).countP (fun i =>
        comb9b b0 b1 b2 b3 b4 b5 b6 gx9b i || comb9b b0 b1 b2 b3 b4 b5 b6 gz9b i) := by
    rw [Symp.weight, List.countP_eq_length_filter]
    have hcard : (Symp.support (genMap9 c)).card =
        (univ.filter fun i : Fin 9 =>
          (comb9b b0 b1 b2 b3 b4 b5 b6 gx9b i ||
            comb9b b0 b1 b2 b3 b4 b5 b6 gz9b i) = true).card := by
      congr 1
      ext i
      rw [Symp.mem_support, mem_filter]
      simp only [mem_univ, true_and, hx i, hz i, Bool.or_eq_true]
      cases comb9b b0 b1 b2 b3 b4 b5 b6 gx9b i <;>
        cases comb9b b0 b1 b2 b3 b4 b5 b6 gz9b i <;> decide
    rw [hcard]
    have hnd : (List.finRange 9).Nodup := List.nodup_finRange 9
    have hfilt : (univ.filter fun i : Fin 9 =>
        (comb9b b0 b1 b2 b3 b4 b5 b6 gx9b i || comb9b b0 b1 b2 b3 b4 b5 b6 gz9b i) = true) =
        ((List.finRange 9).filter fun i =>
          comb9b b0 b1 b2 b3 b4 b5 b6 gx9b i || comb9b b0 b1 b2 b3 b4 b5 b6 gz9b i).toFinset := by
      ext i
      simp
    rw [hfilt, List.toFinset_card_of_nodup (hnd.filter _)]
  rw [hwt_eq]
  exact comb9b_minWeight b0 b1 b2 b3 b4 b5 b6 hnz

/-- **`AME(9, 2q)` for every `q ≥ 4` with `q % 4 ≠ 2`** (Huber–Grassl 2020, Proposition 21):
pairs the 7-generator cyclic `[[9, 2]]₂` stabilizer code (`K = 4`, `A₁ = A₂ = A₃ = A₄ = 0`) with
the punctured `((9, q, 5))_q` quantum MDS code (`exists_pure_quantumMDS_nine`). In particular,
this yields `AME(9, 10)`, `AME(9, 14)`, `AME(9, 18)`, `AME(9, 22)`, `AME(9, 26)`, `AME(9, 30)`,
and every `AME(9, d)` with `d ≡ 2 (mod 4)` and `d ≥ 10`. -/
theorem exists_ame_nine_two_mul {q : ℕ} [NeZero q] (h4 : 4 ≤ q) (hmod : q % 4 ≠ 2) :
    haveI : NeZero (2 * q) := ⟨mul_ne_zero (by decide) (NeZero.ne q)⟩
    ∃ Q : QCode (Fin 9 → ZMod (2 * q)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  have : NeZero (2 * q) := ⟨mul_ne_zero (by decide) (NeZero.ne q)⟩
  let V : Submodule F2 (Symp (Fin 9) F2) := LinearMap.range genMap9
  have hiso : Symp.IsIsotropic V := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    change Symp.form (∑ a : Fin 7, c₂ a • gen9 a) (∑ b : Fin 7, c₁ b • gen9 b) = 0
    rw [map_sum]
    refine sum_eq_zero fun b _ => ?_
    rw [map_smul, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun a _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, gen9_isotropic a b, mul_zero]
  have hinj : Function.Injective genMap9 := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    have hw := genMap9_minWeight c hc0
    rw [hc, Symp.weight_zero] at hw
    omega
  have hdimV : finrank F2 V = 7 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  let S : StabCode (Fin 9) := StabCode.ofHat V hiso
  have hnum : S.numLogical = 2 := by
    have h : S.numLogical + finrank F2 V = Fintype.card (Fin 9) :=
      StabCode.numLogical_ofHat V hiso
    rw [hdimV, Fintype.card_fin] at h
    omega
  have hK₁ : finrank ℂ S.codeSpace = 4 := by
    rw [S.finrank_codeSpace, hnum]
    norm_num
  have hA₁ : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → S.codeSpace.quditWeightCoeff j = 0 := by
    intro j hj1 hj4
    rw [quditWeightCoeff_eq_weightCoeff, S.weightCoeff_codeSpace]
    have hempty : {v : Symp (Fin 9) F2 | v ∈ S.hat ∧ Symp.weight v = j} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hv hw
      rw [StabCode.hat_ofHat] at hv
      obtain ⟨c, rfl⟩ := hv
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp [map_zero] at hw
        omega
      have h5 := genMap9_minWeight c hc0
      omega
    rw [StabCode.weightCount, hempty, Set.ncard_empty, Nat.cast_zero]
  obtain ⟨C₂, hK₂, hP₂⟩ := exists_pure_quantumMDS_nine (d := q) (by omega) hmod
  exact exists_ame_mul_of_weightCoeff_zero_and_pure (d₁ := 2) (d₂ := q) (K := 4) (δ := 4)
    (by omega) hK₁ hA₁ (by omega) hP₂

/-- **Nearly complete all-`d` existence of `AME(9, d)`**: a 9-qudit `AME(9, d)` state exists for
**every** positive integer `d` except `d = 2` (impossible by `QCode.not_ame_nine_qubit`) and the
single remaining case `d = 6`. -/
theorem exists_ame_nine_of_ne_two_ne_six {d : ℕ} [NeZero d] (h2 : d ≠ 2) (h6 : d ≠ 6) :
    ∃ Q : QCode (Fin 9 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  by_cases hd1 : d = 1
  · subst hd1
    exact exists_ame_of_primePow_factors_ge (n := 9) (d := 1) fun p hp hpd =>
      absurd hpd hp.not_dvd_one
  · have h3 : 3 ≤ d := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
    by_cases hmod : d % 4 = 2
    · set q := d / 2
      have hd_eq : d = 2 * q := by omega
      have hq4 : 4 ≤ q := by omega
      have hqmod : q % 4 ≠ 2 := by omega
      have hq_ne : q ≠ 0 := by omega
      have : NeZero q := ⟨hq_ne⟩
      have : NeZero (2 * q) := ⟨mul_ne_zero (by decide) hq_ne⟩
      exact exists_ame_cast (n := 9) hd_eq.symm (exists_ame_nine_two_mul hq4 hqmod)
    · exact exists_ame_nine_of_mod_four_ne_two h3 hmod

end AMENinePairing

end QCode
