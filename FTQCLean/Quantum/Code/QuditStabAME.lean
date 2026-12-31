/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QuditGraphAME
import FTQCLean.Quantum.Code.QuditMDSAME
import FTQCLean.Quantum.Code.QuditAMEShadow

/-!
# Self-Dual Qudit Stabilizer AME States: `AME(10, 3)`, `AME(9, 3)`, and `AME(8, 5)`

We develop a general bridge from self-dual isotropic symplectic subspaces over `ZMod p` (odd
prime `p`) and Hermitian self-dual `[2k, k, k + 1]_{p²}` MDS codes over the quadratic extension
`𝔽_{p²} = 𝔽_p[α]/(α² = r)` to pure `((n, 1, d'))_p` quantum states (`QCode.IsQuditPure`),
together with computational-basis measurement reduction (`[[n + 1, 0, d' + 1]]_p → [[n, 0, d']]_p`).

## Main results

* `QuditStabCode.exists_isQuditPure_of_selfDualSymp`: every `|ι|`-dimensional isotropic subspace
  `W ≤ Symp ι (ZMod p)` (odd prime `p`) of minimum symplectic weight `≥ d'` yields a pure
  `((|ι|, 1, d'))_p` state via `QuditStabCode.ofIsotropic` and `quditDualWeightCoeff_codeSpace`.
* `QuditStabCode.exists_selfDualSymp_pred`: puncturing / measurement reduction turns a self-dual
  `[[n + 1, 0, d' + 1]]_p` symplectic subspace (`d' ≥ 1`) into a self-dual `[[n, 0, d']]_p` one.
* `QuditStabAME.exists_selfDualSymp_of_hermitianUnitaryMDS`: any `k × k` matrix `M` over
  `QuadExt p r ≅ 𝔽_{p²}` satisfying `M M† = -I_k` with all square submatrices invertible produces
  a self-dual `[[2k, 0, k + 1]]_p` symplectic subspace (`AME(2k, p)`).
* `QCode.exists_ame_ten_qutrit`: existence of **`AME(10, 3)`** (`[[10, 0, 6]]_3`, the largest
  known qutrit AME state; Rains 1999; Helwig 2013; Huber–Grassl 2020) via a circulant Hermitian
  self-dual `[10, 5, 6]_9` MDS code over `GF(9)`.
* `QCode.exists_ame_nine_qutrit`: existence of **`AME(9, 3)`** (`[[9, 0, 5]]_3`) by puncturing
  `AME(10, 3)`.
* `QCode.exists_ame_qutrit_le_ten_iff`: **complete classification of qutrit `AME(n, 3)` for all
  `1 ≤ n ≤ 10`**: `AME(n, 3)` exists if and only if `n ≠ 8`.
* `QCode.exists_ame_eight_ququint`: existence of **`AME(8, 5)`** (`[[8, 0, 5]]_5`; Grassl–Rötteler
  2015; Huber–Grassl 2020) via a bordered-circulant Hermitian self-dual `[8, 4, 5]_{25}` MDS code
  over `GF(25)`.
* `QCode.exists_ame_ten_ququint`, `QCode.exists_ame_nine_ququint`, `QCode.exists_ame_ten_qusept`,
  `QCode.exists_ame_nine_qusept`: **`AME(10, 5)`**, **`AME(9, 5)`**, **`AME(10, 7)`**, and
  **`AME(9, 7)`** via circulant Hermitian self-dual MDS codes over `GF(25)` and `GF(49)` and
  puncturing.
* `QCode.exists_ame_eight_of_primePow_factors_ge_five`, `QCode.exists_ame_nine_of_odd`,
  `QCode.exists_ame_ten_of_odd`: MacNeish-type composite existence of `AME(8, d)` for all `d ≥ 1`
  with prime-power factors `≥ 5`, and of **`AME(9, d)` and `AME(10, d)` for every odd `d ≥ 3`**
  (and all `d` with `2^e ∥ d` having `e = 0` or `e ≥ 3`, resp. `e ≥ 4`).
-/

open scoped BigOperators Matrix
open Finset Module

namespace QuditStabCode

/-! ### Self-dual prime-dimensional qudit stabilizer purity and puncturing -/

/-- A self-dual isotropic subspace `W ≤ Symp ι (ZMod p)` (odd prime `p`) of minimum symplectic
weight at least `d'` produces a pure `((|ι|, 1, d'))_p` quantum state. -/
theorem exists_isQuditPure_of_selfDualSymp {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule (ZMod p) (Symp ι (ZMod p)))
    (hiso : Symp.IsIsotropic W)
    (hdim : finrank (ZMod p) W = Fintype.card ι)
    {d' : ℕ} (hwt : ∀ v ∈ W, v ≠ 0 → d' ≤ Symp.weight v) :
    ∃ Q : QCode (ι → ZMod p), finrank ℂ Q = 1 ∧ Q.IsQuditPure d' := by
  classical
  let S : QuditStabCode p ι := QuditStabCode.ofIsotropic hp W hiso
  have hhat : S.hat = W := QuditStabCode.hat_ofIsotropic hp W hiso
  have hrank : S.rank = Fintype.card ι := by
    rw [QuditStabCode.rank_ofIsotropic, hdim]
  have hnum : S.numLogical = 0 := by
    have hsum := S.rank_add_numLogical
    omega
  have hdual : Symp.dual S.hat = W := by
    rw [← hhat]
    exact (QuditStabCode.numLogical_eq_zero_iff S).1 hnum
  refine ⟨S.codeSpace, ?_, ?_⟩
  · rw [S.finrank_codeSpace, hnum, pow_zero]
  · rw [QCode.isQuditPure_iff_quditDualWeightCoeff]
    intro j hj0 hjd
    rw [QuditStabCode.quditDualWeightCoeff_codeSpace, hdual]
    have hempty : (Finset.univ.filter fun v : Symp ι (ZMod p) =>
        Symp.weight v = j ∧ v ∈ W) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ ⟨hwv, hvW⟩
      have hv0 : v ≠ 0 := by
        intro h0
        rw [h0, Symp.weight_zero] at hwv
        omega
      have hge := hwt v hvW hv0
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Reindexing sites along an equivalence `e : ι ≃ κ` preserves self-dual isotropic subspaces and
their minimum symplectic weight. -/
theorem exists_selfDualSymp_equiv {p : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (W : Submodule (ZMod p) (Symp ι (ZMod p)))
    (hiso : Symp.IsIsotropic W) (hdim : finrank (ZMod p) W = Fintype.card ι)
    {d' : ℕ} (hwt : ∀ v ∈ W, v ≠ 0 → d' ≤ Symp.weight v) :
    ∃ W' : Submodule (ZMod p) (Symp κ (ZMod p)),
      Symp.IsIsotropic W' ∧ finrank (ZMod p) W' = Fintype.card κ ∧
      ∀ v ∈ W', v ≠ 0 → d' ≤ Symp.weight v := by
  classical
  let φ : Symp ι (ZMod p) ≃ₗ[ZMod p] Symp κ (ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (Equiv.sumCongr e.symm e.symm)
  have hφ_inl : ∀ (v : Symp ι (ZMod p)) (k : κ), φ v (Sum.inl k) = v (Sum.inl (e.symm k)) :=
    fun _ _ => rfl
  have hφ_inr : ∀ (v : Symp ι (ZMod p)) (k : κ), φ v (Sum.inr k) = v (Sum.inr (e.symm k)) :=
    fun _ _ => rfl
  have hform : ∀ u v : Symp ι (ZMod p), Symp.form (φ u) (φ v) = Symp.form u v := by
    intro u v
    simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, hφ_inl, hφ_inr]
    rw [e.symm.sum_comp (fun i => u (Sum.inr i) * v (Sum.inl i)),
      e.symm.sum_comp (fun i => u (Sum.inl i) * v (Sum.inr i))]
  have hweight : ∀ v : Symp ι (ZMod p), Symp.weight (φ v) = Symp.weight v := by
    intro v
    simp only [Symp.weight, Symp.support]
    refine Finset.card_bij (fun k _ => e.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_inl, hφ_inr] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h
      exact e.symm.injective h
    · intro i hi
      refine ⟨e i, ?_, e.symm_apply_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_inl, hφ_inr,
        e.symm_apply_apply] at hi ⊢
      exact hi
  refine ⟨W.map φ.toLinearMap, ?_, ?_, ?_⟩
  · rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, hform]
    exact Symp.isIsotropic_iff.1 hiso u hu v hv
  · rw [LinearEquiv.finrank_map_eq, hdim, Fintype.card_congr e]
  · rintro _ ⟨u, hu, rfl⟩ hne
    rw [LinearEquiv.coe_toLinearMap, hweight]
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    exact hwt u hu hu0

/-- **Stabilizer puncturing / measurement reduction**: measuring the last qudit in the
computational basis turns any self-dual `[[n + 1, 0, d' + 1]]_p` isotropic subspace (`d' ≥ 1`)
into a self-dual `[[n, 0, d']]_p` isotropic subspace on `Fin n`. -/
theorem exists_selfDualSymp_pred {p : ℕ} [Fact p.Prime] {n d' : ℕ} (hd : 1 ≤ d')
    (W : Submodule (ZMod p) (Symp (Fin (n + 1)) (ZMod p)))
    (hiso : Symp.IsIsotropic W)
    (hdim : finrank (ZMod p) W = n + 1)
    (hwt : ∀ v ∈ W, v ≠ 0 → d' + 1 ≤ Symp.weight v) :
    ∃ W' : Submodule (ZMod p) (Symp (Fin n) (ZMod p)),
      Symp.IsIsotropic W' ∧ finrank (ZMod p) W' = n ∧
      ∀ v ∈ W', v ≠ 0 → d' ≤ Symp.weight v := by
  have hdual_eq : Symp.dual W = W := by
    have hle : W ≤ Symp.dual W := hiso
    have hsum := Symp.finrank_add_finrank_dual W
    rw [Fintype.card_fin] at hsum
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  let ev : W →ₗ[ZMod p] ZMod p :=
    (LinearMap.proj (Fin.last n)).comp (Symp.x.comp W.subtype)
  let W₀ : Submodule (ZMod p) W := LinearMap.ker ev
  have hev_ne : ∃ w : W, ev w ≠ 0 := by
    by_contra h
    push Not at h
    let e : Symp (Fin (n + 1)) (ZMod p) := Symp.mk 0 (Pi.single (Fin.last n) 1)
    have he_dual : e ∈ Symp.dual W := by
      rw [Symp.mem_dual']
      intro v hv
      have hvx : v (Sum.inl (Fin.last n)) = 0 := h ⟨v, hv⟩
      rw [Symp.form_apply]
      simp only [e, Symp.z_mk, dotProduct, Symp.x_apply]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [hvx]
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have heW : e ∈ W := hdual_eq ▸ he_dual
    have he0 : e ≠ 0 := by
      intro h0
      have := congrArg (fun v => Symp.z v (Fin.last n)) h0
      simp [e] at this
    have hsupp : Symp.support e ⊆ {Fin.last n} := by
      intro i hi
      rw [Finset.mem_singleton]
      rw [Symp.mem_support] at hi
      by_contra hne
      simp [e, Pi.single_eq_of_ne hne] at hi
    have hle1 : Symp.weight e ≤ 1 :=
      (Finset.card_le_card hsupp).trans (by simp)
    have hge := hwt e heW he0
    omega
  have hrange_top : LinearMap.range ev = ⊤ := by
    obtain ⟨w, hw⟩ := hev_ne
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨(c * (ev w)⁻¹) • w, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw]⟩
  have hdimW₀ : finrank (ZMod p) W₀ = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hrange_top, finrank_top, Module.finrank_self, hdim] at hrn
    change finrank (ZMod p) (LinearMap.ker ev) = n
    omega
  let proj : Symp (Fin (n + 1)) (ZMod p) →ₗ[ZMod p] Symp (Fin n) (ZMod p) :=
    LinearMap.funLeft (ZMod p) (ZMod p) (Sum.map Fin.castSucc Fin.castSucc)
  let f : W₀ →ₗ[ZMod p] Symp (Fin n) (ZMod p) := proj.comp (W.subtype.comp W₀.subtype)
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    have huW0 : u.val.val ≠ 0 := fun h0 => hu0 (Subtype.ext (Subtype.ext h0))
    have hsupp : Symp.support u.val.val ⊆ {Fin.last n} := by
      intro j hj
      rw [Finset.mem_singleton]
      revert hj
      refine Fin.lastCases (fun _ => rfl) (fun i hj => ?_) j
      exfalso
      have hx0 : u.val.val (Sum.inl i.castSucc) = 0 := congrFun hu (Sum.inl i)
      have hz0 : u.val.val (Sum.inr i.castSucc) = 0 := congrFun hu (Sum.inr i)
      rw [Symp.mem_support] at hj
      exact hj.elim (fun h => h hx0) (fun h => h hz0)
    have hle1 : Symp.weight u.val.val ≤ 1 :=
      (Finset.card_le_card hsupp).trans (by simp)
    have hge := hwt u.val.val u.val.property huW0
    omega
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hux : Symp.x u.val.val (Fin.last n) = 0 := u.property
    have hvx : Symp.x v.val.val (Fin.last n) = 0 := v.property
    have hform0 : Symp.form u.val.val v.val.val = 0 :=
      Symp.isIsotropic_iff.1 hiso u.val.val u.val.property v.val.val v.val.property
    rw [← hform0]
    simp only [Symp.form_apply, dotProduct, Fin.sum_univ_castSucc, f, proj,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.funLeft_apply,
      Symp.x_apply, Symp.z_apply, Sum.map_inl, Sum.map_inr]
    rw [Symp.x_apply] at hux hvx
    rw [hux, hvx]
    ring
  · rw [LinearMap.finrank_range_of_inj hfinj, hdimW₀]
  · rintro _ ⟨u, rfl⟩ hne
    have hu0 : u.val.val ≠ 0 := by
      intro h0
      apply hne
      have hu' : u = 0 := Subtype.ext (Subtype.ext h0)
      rw [hu', map_zero]
    have hge := hwt u.val.val u.val.property hu0
    have hsupp : Symp.support u.val.val ⊆
        (Symp.support (f u)).image Fin.castSucc ∪ {Fin.last n} := by
      intro j hj
      revert hj
      refine Fin.lastCases (fun _ => by simp) (fun i hj => ?_) j
      rw [Finset.mem_union]
      left
      refine Finset.mem_image.2 ⟨i, ?_, rfl⟩
      rw [Symp.mem_support] at hj ⊢
      exact hj
    have hcard : Symp.weight u.val.val ≤ Symp.weight (f u) + 1 := by
      calc Symp.weight u.val.val
          ≤ ((Symp.support (f u)).image Fin.castSucc ∪ {Fin.last n}).card :=
            Finset.card_le_card hsupp
        _ ≤ ((Symp.support (f u)).image Fin.castSucc).card + ({Fin.last n} : Finset _).card :=
            Finset.card_union_le _ _
        _ ≤ Symp.weight (f u) + 1 := by
            rw [Finset.card_singleton]
            gcongr
            exact Finset.card_image_le
    omega

end QuditStabCode

namespace QuditStabAME

/-! ### Recursive Laplace determinant and computable submatrix invertibility -/

/-- Recursive Laplace expansion along row `0` of an `n × n` matrix, avoiding `Equiv.Perm`
enumeration so that `decide` evaluates small determinants quickly in the kernel. -/
def detLaplace {R : Type*} [CommRing R] : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | _ + 1, A =>
    ∑ j : Fin _, (-1 : R) ^ (j : ℕ) * A 0 j * detLaplace (A.submatrix Fin.succ j.succAbove)

/-- `detLaplace` agrees with `Matrix.det`. -/
theorem detLaplace_eq_det {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R), detLaplace A = A.det
  | 0, A => by simp [detLaplace]
  | _ + 1, A => by
    rw [detLaplace, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [detLaplace_eq_det (A.submatrix Fin.succ j.succAbove)]

/-- All strictly increasing `s`-tuples of elements drawn in order from a list `l`. -/
def subvecs {α : Type*} : (s : ℕ) → List α → List (Fin s → α)
  | 0, _ => [Fin.elim0]
  | _ + 1, [] => []
  | s + 1, a :: as =>
    (subvecs s as).map (Fin.cons a) ++ subvecs (s + 1) as

/-- Every strictly increasing `s`-tuple whose values lie in a strictly sorted list `l` belongs to
`subvecs s l`. -/
theorem mem_subvecs_of_strictMono {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· < ·) →
    ∀ {s : ℕ} (f : Fin s → α), StrictMono f → (∀ i, f i ∈ l) → f ∈ subvecs s l
  | _, _, 0, f, _, _ => by
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [subvecs]
  | [], _, _ + 1, f, _, hmem => absurd (hmem 0) (by simp)
  | a :: as, hpw, s + 1, f, hf, hmem => by
    have ⟨ha, has⟩ := List.pairwise_cons.1 hpw
    simp only [subvecs, List.mem_append, List.mem_map]
    by_cases h0 : f 0 = a
    · left
      refine ⟨f ∘ Fin.succ,
        mem_subvecs_of_strictMono has (f ∘ Fin.succ) (hf.comp Fin.strictMono_succ) ?_, ?_⟩
      · intro i
        have hlt : a < f i.succ := h0 ▸ hf (Fin.succ_pos i)
        exact (List.mem_cons.1 (hmem i.succ)).resolve_left (ne_of_gt hlt)
      · funext j
        refine Fin.cases ?_ (fun _ => rfl) j
        simpa using h0.symm
    · right
      have hf0 : f 0 ∈ as := (List.mem_cons.1 (hmem 0)).resolve_left h0
      have hlt0 : a < f 0 := ha _ hf0
      refine mem_subvecs_of_strictMono has f hf fun i => ?_
      have hlt : a < f i := lt_of_lt_of_le hlt0 (hf.monotone (Fin.zero_le i))
      exact (List.mem_cons.1 (hmem i)).resolve_left (ne_of_gt hlt)

/-- `List.finRange k` is strictly increasing. -/
theorem pairwise_lt_finRange (k : ℕ) : (List.finRange k).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [List.getElem_finRange] using hij

/-- Computable Boolean check that every nonempty square submatrix of `M` has nonzero Laplace
determinant. -/
def allSubmatrixDetNeZero {R : Type*} [CommRing R] [DecidableEq R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) : Bool :=
  (List.range k).all fun s =>
    let subs := subvecs (s + 1) (List.finRange k)
    subs.all fun r => subs.all fun c => decide (detLaplace (M.submatrix r c) ≠ 0)

/-- Soundness of `allSubmatrixDetNeZero`: if it returns `true`, every nonempty square submatrix
indexed by strictly increasing maps has nonzero `Matrix.det`. -/
theorem det_submatrix_ne_zero_of_allSubmatrixDetNeZero {R : Type*} [CommRing R] [DecidableEq R]
    {k : ℕ} (M : Matrix (Fin k) (Fin k) R) (h : allSubmatrixDetNeZero M = true)
    {s : ℕ} (hs : 1 ≤ s) (r c : Fin s → Fin k) (hr : StrictMono r) (hc : StrictMono c) :
    (M.submatrix r c).det ≠ 0 := by
  have hsk : s ≤ k := by
    simpa using Fintype.card_le_of_injective r hr.injective
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hs' : s' ∈ List.range k := List.mem_range.2 (by omega)
  have h1 := List.all_eq_true.1 h s' hs'
  have hr_mem : r ∈ subvecs (s' + 1) (List.finRange k) :=
    mem_subvecs_of_strictMono (pairwise_lt_finRange k) r hr fun _ => List.mem_finRange _
  have hc_mem : c ∈ subvecs (s' + 1) (List.finRange k) :=
    mem_subvecs_of_strictMono (pairwise_lt_finRange k) c hc fun _ => List.mem_finRange _
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 r hr_mem) c hc_mem
  rw [← detLaplace_eq_det]
  exact of_decide_eq_true h2

/-! ### Quadratic extension `QuadExt p r = 𝔽_p[α]/(α² = r)` -/

/-- Elements of the quadratic extension `𝔽_p[α]/(α² = r)`, represented as pairs `re + im · α`. -/
@[ext]
structure QuadExt (p : ℕ) (r : ZMod p) where
  re : ZMod p
  im : ZMod p
deriving DecidableEq

namespace QuadExt

variable {p : ℕ} {r : ZMod p}

instance : Zero (QuadExt p r) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt p r) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt p r) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExt p r) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExt p r) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadExt p r) :=
  ⟨fun x y => ⟨x.re * y.re + r * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : SMul (ZMod p) (QuadExt p r) := ⟨fun c x => ⟨c * x.re, c * x.im⟩⟩

/-- Frobenius conjugation `a + b α ↦ a - b α`. -/
def conj (x : QuadExt p r) : QuadExt p r := ⟨x.re, -x.im⟩

/-- Field norm `N(a + b α) = a² - r b² ∈ ZMod p`. -/
def norm (x : QuadExt p r) : ZMod p := x.re * x.re - r * x.im * x.im

@[simp] theorem zero_re : (0 : QuadExt p r).re = 0 := rfl
@[simp] theorem zero_im : (0 : QuadExt p r).im = 0 := rfl
@[simp] theorem one_re : (1 : QuadExt p r).re = 1 := rfl
@[simp] theorem one_im : (1 : QuadExt p r).im = 0 := rfl
@[simp] theorem add_re (x y : QuadExt p r) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : QuadExt p r) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : QuadExt p r) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : QuadExt p r) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : QuadExt p r) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : QuadExt p r) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : QuadExt p r) :
    (x * y).re = x.re * y.re + r * x.im * y.im := rfl
@[simp] theorem mul_im (x y : QuadExt p r) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem smul_re (c : ZMod p) (x : QuadExt p r) : (c • x).re = c * x.re := rfl
@[simp] theorem smul_im (c : ZMod p) (x : QuadExt p r) : (c • x).im = c * x.im := rfl
@[simp] theorem conj_re (x : QuadExt p r) : x.conj.re = x.re := rfl
@[simp] theorem conj_im (x : QuadExt p r) : x.conj.im = -x.im := rfl

instance : CommRing (QuadExt p r) where
  add_assoc a b c := by ext <;> (simp; ring)
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> (simp; ring)
  mul_assoc a b c := by ext <;> (simp; ring)
  left_distrib a b c := by ext <;> (simp; ring)
  right_distrib a b c := by ext <;> (simp; ring)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> (simp; ring)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module (ZMod p) (QuadExt p r) where
  one_smul x := by ext <;> simp
  mul_smul c₁ c₂ x := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp [mul_add]
  add_smul c₁ c₂ x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- `QuadExt p r` is `ZMod p`-linearly equivalent to `ZMod p × ZMod p`. -/
def linearEquivProd : QuadExt p r ≃ₗ[ZMod p] ZMod p × ZMod p where
  toFun x := (x.re, x.im)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem conj_zero : conj (0 : QuadExt p r) = 0 := by ext <;> simp
theorem conj_add (x y : QuadExt p r) : conj (x + y) = conj x + conj y := by
  ext
  · simp
  · simp; ring

theorem conj_mul (x y : QuadExt p r) : conj (x * y) = conj x * conj y := by
  ext
  · simp
  · simp; ring

theorem conj_sum {ι : Type*} (s : Finset ι) (f : ι → QuadExt p r) :
    conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conj_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, conj_add, ih]

theorem sum_im {ι : Type*} (s : Finset ι) (f : ι → QuadExt p r) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem mul_conj_im (x y : QuadExt p r) :
    (x * conj y).im = x.im * y.re - x.re * y.im := by
  simp [sub_eq_add_neg, add_comm]

theorem ne_zero_iff (x : QuadExt p r) : x ≠ 0 ↔ x.re ≠ 0 ∨ x.im ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (QuadExt.ext h'.1 h'.2)
  · intro h h0
    rcases h with hre | him
    · exact hre (by simp [h0])
    · exact him (by simp [h0])

section Field

variable [Fact p.Prime]

instance : Inv (QuadExt p r) :=
  ⟨fun x => let n := (norm x)⁻¹; ⟨x.re * n, -(x.im * n)⟩⟩

theorem norm_ne_zero (hr : ∀ a : ZMod p, a * a ≠ r) {x : QuadExt p r} (hx : x ≠ 0) :
    norm x ≠ 0 := by
  intro h0
  rw [norm, sub_eq_zero] at h0
  by_cases him : x.im = 0
  · rw [him, mul_zero] at h0
    have hre : x.re = 0 := mul_self_eq_zero.1 h0
    exact hx (QuadExt.ext hre him)
  · have hsq : (x.re * x.im⁻¹) * (x.re * x.im⁻¹) = r := by
      have h1 : x.re * x.re = r * (x.im * x.im) := by
        simpa [mul_assoc] using h0
      calc (x.re * x.im⁻¹) * (x.re * x.im⁻¹)
          = (x.re * x.re) * (x.im⁻¹ * x.im⁻¹) := by ring
        _ = (r * (x.im * x.im)) * (x.im⁻¹ * x.im⁻¹) := by rw [h1]
        _ = r * ((x.im * x.im⁻¹) * (x.im * x.im⁻¹)) := by ring
        _ = r := by rw [mul_inv_cancel₀ him]; ring
    exact hr _ hsq

/-- When `r` is a non-square in `ZMod p`, `QuadExt p r` is a field (`≅ 𝔽_{p²}`). -/
@[instance_reducible]
def fieldOfNonSquare (hr : ∀ a : ZMod p, a * a ≠ r) : Field (QuadExt p r) where
  __ := (inferInstance : CommRing (QuadExt p r))
  inv := Inv.inv
  inv_zero := by
    change (⟨0 * (norm (0 : QuadExt p r))⁻¹, -(0 * (norm (0 : QuadExt p r))⁻¹)⟩ :
      QuadExt p r) = 0
    ext <;> simp
  mul_inv_cancel x hx := by
    have hn : norm x ≠ 0 := norm_ne_zero hr hx
    ext
    · change x.re * (x.re * (norm x)⁻¹) + r * x.im * -(x.im * (norm x)⁻¹) = 1
      have hfac : x.re * (x.re * (norm x)⁻¹) + r * x.im * -(x.im * (norm x)⁻¹) =
          norm x * (norm x)⁻¹ := by
        simp only [norm]; ring
      rw [hfac, mul_inv_cancel₀ hn]
    · change x.re * -(x.im * (norm x)⁻¹) + x.im * (x.re * (norm x)⁻¹) = 0
      ring
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.re h)⟩
  nnqsmul := _
  qsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul_def := fun _ _ => rfl

end Field

end QuadExt

/-! ### Hermitian unitary MDS codes → self-dual symplectic subspaces -/

/-- A `k × k` Hermitian-unitary MDS matrix `M` over `QuadExt p r ≅ 𝔽_{p²}` (`M M† = -I_k`, all
nonempty square submatrices invertible) produces a `2k`-dimensional self-dual isotropic subspace
of `Symp (Fin (2 * k)) (ZMod p)` with minimum symplectic weight at least `k + 1`. -/
theorem exists_selfDualSymp_of_hermitianUnitaryMDS {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (hr : ∀ a : ZMod p, a * a ≠ r) {k : ℕ} (M : Matrix (Fin k) (Fin k) (QuadExt p r))
    (hunit : ∀ i j : Fin k, ∑ l : Fin k, M i l * (M j l).conj = if i = j then -1 else 0)
    (hmds : allSubmatrixDetNeZero M = true) :
    ∃ W : Submodule (ZMod p) (Symp (Fin (2 * k)) (ZMod p)),
      Symp.IsIsotropic W ∧ finrank (ZMod p) W = 2 * k ∧
      ∀ v ∈ W, v ≠ 0 → k + 1 ≤ Symp.weight v := by
  let _ : Field (QuadExt p r) := QuadExt.fieldOfNonSquare hr
  let encode : (Fin k → QuadExt p r) → (Fin k ⊕ Fin k → QuadExt p r) :=
    fun u => Sum.elim u (Mᵀ.mulVec u)
  let toSymp : (Fin k → QuadExt p r) →ₗ[ZMod p] Symp (Fin k ⊕ Fin k) (ZMod p) :=
    { toFun := fun u => Symp.mk (fun t => (encode u t).re) (fun t => (encode u t).im)
      map_add' := fun u v => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j => simp [encode, Matrix.mulVec_add]
      map_smul' := fun c u => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j =>
          have hmul : ∀ i : Fin k, M i j * (c • u i) = c • (M i j * u i) := fun i => by
            ext <;> (simp; ring)
          have hsum : (Mᵀ.mulVec (c • u)) j = c • (Mᵀ.mulVec u) j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, hmul]
            rw [Finset.smul_sum]
          simp [encode, hsum] }
  have hinj : Function.Injective toSymp := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext i
    have hre : (u i).re = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inl (Sum.inl i))
    have him : (u i).im = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inr (Sum.inl i))
    exact QuadExt.ext hre him
  have hdim_dom : finrank (ZMod p) (Fin k → QuadExt p r) = 2 * k := by
    have : Module.Finite (ZMod p) (QuadExt p r) :=
      Module.Finite.equiv (QuadExt.linearEquivProd (p := p) (r := r)).symm
    have h2 : finrank (ZMod p) (QuadExt p r) = 2 := by
      rw [(QuadExt.linearEquivProd (p := p) (r := r)).finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, h2, mul_comm]
  have hiso : Symp.IsIsotropic (LinearMap.range toSymp) := by
    rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hherm : ∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, QuadExt.conj_sum, QuadExt.conj_mul]
      have hrhs : ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
            ∑ l : Fin k, (M l j).conj * (v l).conj =
          -(∑ i : Fin k, u i * (v i).conj) := by
        calc ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
                ∑ l : Fin k, (M l j).conj * (v l).conj
            = ∑ j : Fin k, ∑ i : Fin k, ∑ l : Fin k,
                u i * (v l).conj * (M i j * (M l j).conj) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj *
                ∑ j : Fin k, M i j * (M l j).conj := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj * (if i = l then -1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hunit i l]
          _ = -(∑ i : Fin k, u i * (v i).conj) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp
      rw [hrhs, add_neg_cancel]
    have him0 : (∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj).im = 0 := by
      rw [hherm, QuadExt.zero_im]
    rw [QuadExt.sum_im] at him0
    simp_rw [QuadExt.mul_conj_im] at him0
    rw [Symp.form_apply]
    simp only [toSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, dotProduct,
      ← Finset.sum_sub_distrib]
    exact him0
  have hwt : ∀ v ∈ LinearMap.range toSymp, v ≠ 0 → k + 1 ≤ Symp.weight v := by
    rintro _ ⟨u, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    let S : Finset (Fin k) := Finset.univ.filter fun i => u i ≠ 0
    let T : Finset (Fin k) := Finset.univ.filter fun j => (Mᵀ.mulVec u) j ≠ 0
    have hwt_eq : Symp.weight (toSymp u) = S.card + T.card := by
      rw [Symp.weight, Symp.support]
      have hcard : (Finset.univ.filter fun t : Fin k ⊕ Fin k =>
          (toSymp u) (Sum.inl t) ≠ 0 ∨ (toSymp u) (Sum.inr t) ≠ 0).card =
          (Finset.univ.filter fun t : Fin k ⊕ Fin k => encode u t ≠ 0).card := by
        congr 1
        ext t
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [toSymp, QuadExt.ne_zero_iff]
      rw [hcard, Finset.card_filter, Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, S, T, Finset.card_filter]
      congr 1
    rw [hwt_eq]
    by_contra hlt
    have hle : S.card + T.card ≤ k := by omega
    have hSpos : 1 ≤ S.card := by
      have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.1 hu0
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hTc_card : S.card ≤ Tᶜ.card := by
      have hsum : T.card + Tᶜ.card = k := by
        simp
      omega
    obtain ⟨R, hRTc, hRcard⟩ := Finset.exists_subset_card_eq hTc_card
    let cEmb : Fin S.card ↪o Fin k := S.orderEmbOfFin rfl
    let rEmb : Fin S.card ↪o Fin k := R.orderEmbOfFin hRcard
    have hsub_zero : (M.submatrix cEmb rEmb)ᵀ.mulVec (u ∘ cEmb) = 0 := by
      funext a
      have haR : rEmb a ∈ R := Finset.orderEmbOfFin_mem R hRcard a
      have haT : rEmb a ∉ T := Finset.mem_compl.1 (hRTc haR)
      have hv0 : (Mᵀ.mulVec u) (rEmb a) = 0 := by
        by_contra hne0
        exact haT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
      rw [Pi.zero_apply, ← hv0]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      calc ∑ b : Fin S.card, M (cEmb b) (rEmb a) * u (cEmb b)
          = ∑ i ∈ S, M i (rEmb a) * u i := by
            refine Finset.sum_bij (fun b _ => cEmb b) ?_ ?_ ?_ ?_
            · intro b _; exact Finset.orderEmbOfFin_mem S rfl b
            · intro b₁ _ b₂ _ h; exact cEmb.injective h
            · intro i hi
              obtain ⟨b, hb⟩ : ∃ b, cEmb b = i := by
                have hmem : i ∈ Set.range cEmb := by
                  simpa [cEmb, Finset.range_orderEmbOfFin] using hi
                exact hmem
              exact ⟨b, Finset.mem_univ _, hb⟩
            · intro _ _; rfl
        _ = ∑ i : Fin k, M i (rEmb a) * u i := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiS => ?_
            have hui : u i = 0 := by
              by_contra hne0
              exact hiS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
            simp [hui]
    have hdet : (M.submatrix cEmb rEmb)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact det_submatrix_ne_zero_of_allSubmatrixDetNeZero M hmds hSpos cEmb rEmb
        cEmb.strictMono rEmb.strictMono
    have hunitM : IsUnit (M.submatrix cEmb rEmb)ᵀ :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    have hu_comp_zero : u ∘ cEmb = 0 := by
      obtain ⟨B, hB⟩ := hunitM
      rw [← hB] at hsub_zero
      have hmul := congrArg (B.inv.mulVec) hsub_zero
      rw [Matrix.mulVec_mulVec, B.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    have h0S : cEmb ⟨0, hSpos⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hSpos⟩
    have hne0 : u (cEmb ⟨0, hSpos⟩) ≠ 0 := (Finset.mem_filter.1 h0S).2
    exact hne0 (congrFun hu_comp_zero ⟨0, hSpos⟩)
  have hdim_range : finrank (ZMod p) (LinearMap.range toSymp) =
      Fintype.card (Fin k ⊕ Fin k) := by
    rw [LinearMap.finrank_range_of_inj hinj, hdim_dom, Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    finSumFinEquiv.trans (finCongr (by omega))
  simpa [Fintype.card_fin] using
    QuditStabCode.exists_selfDualSymp_equiv e (LinearMap.range toSymp) hiso hdim_range hwt

/-! ### Explicit Hermitian self-dual `[10, 5, 6]_9` MDS code for `AME(10, 3)` and `AME(9, 3)` -/

/-- `2` is a non-square in `ZMod 3`, so `QuadExt 3 2 ≅ GF(9)`. -/
private theorem zmod3_nonSquare_two : ∀ a : ZMod 3, a * a ≠ (2 : ZMod 3) := by decide

/-- First row of the circulant Hermitian-unitary `5 × 5` MDS matrix over `GF(9) = QuadExt 3 2`. -/
private def row5GF9 : Fin 5 → QuadExt 3 2
  | ⟨0, _⟩ => ⟨0, 1⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨1, 1⟩
  | ⟨3, _⟩ => ⟨2, 1⟩
  | ⟨4, _⟩ => ⟨1, 1⟩

/-- The `5 × 5` circulant matrix `M₅` over `GF(9)` whose `[I₅ | M₅]` generator yields a
Hermitian self-dual `[10, 5, 6]_9` MDS code. -/
private def mat5GF9 : Matrix (Fin 5) (Fin 5) (QuadExt 3 2) :=
  Matrix.of fun i j => row5GF9 (j - i)

private theorem mat5GF9_unitary :
    ∀ i j : Fin 5, ∑ l : Fin 5, mat5GF9 i l * (mat5GF9 j l).conj = if i = j then -1 else 0 := by
  decide

private theorem mat5GF9_mds : allSubmatrixDetNeZero mat5GF9 = true := by
  decide

/-- Self-dual `[[10, 0, 6]]_3` isotropic symplectic subspace for `AME(10, 3)`. -/
theorem exists_selfDualSymp_ten_qutrit :
    ∃ W : Submodule (ZMod 3) (Symp (Fin 10) (ZMod 3)),
      Symp.IsIsotropic W ∧ finrank (ZMod 3) W = 10 ∧
      ∀ v ∈ W, v ≠ 0 → 6 ≤ Symp.weight v :=
  exists_selfDualSymp_of_hermitianUnitaryMDS zmod3_nonSquare_two mat5GF9
    mat5GF9_unitary mat5GF9_mds

/-! ### Explicit Hermitian self-dual `[8, 4, 5]_{25}` MDS code for `AME(8, 5)` -/

/-- `2` is a non-square in `ZMod 5`, so `QuadExt 5 2 ≅ GF(25)`. -/
theorem zmod5_nonSquare_two : ∀ a : ZMod 5, a * a ≠ (2 : ZMod 5) := by decide

/-- Bordered-circulant `4 × 4` Hermitian-unitary MDS matrix over `GF(25) = QuadExt 5 2` whose
`[I₄ | M₄]` generator yields a Hermitian self-dual `[8, 4, 5]_{25}` MDS code. -/
def mat4GF25 : Matrix (Fin 4) (Fin 4) (QuadExt 5 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, _ => ⟨1, 0⟩
    | _, 0 => ⟨1, 0⟩
    | 1, 1 => ⟨2, 2⟩
    | 1, 2 => ⟨3, 0⟩
    | 1, 3 => ⟨4, 3⟩
    | 2, 1 => ⟨4, 3⟩
    | 2, 2 => ⟨2, 2⟩
    | 2, 3 => ⟨3, 0⟩
    | 3, 1 => ⟨3, 0⟩
    | 3, 2 => ⟨4, 3⟩
    | _, _ => ⟨2, 2⟩

theorem mat4GF25_unitary :
    ∀ i j : Fin 4, ∑ l : Fin 4, mat4GF25 i l * (mat4GF25 j l).conj = if i = j then -1 else 0 := by
  decide

theorem mat4GF25_mds : allSubmatrixDetNeZero mat4GF25 = true := by
  decide

/-! ### Explicit Hermitian self-dual `[10, 5, 6]_{25}` MDS code for `AME(10, 5)` and `AME(9, 5)` -/

/-- First row of the circulant Hermitian-unitary `5 × 5` MDS matrix over `GF(25) = QuadExt 5 2`. -/
def row5GF25 : Fin 5 → QuadExt 5 2
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨0, 4⟩
  | ⟨3, _⟩ => ⟨4, 2⟩
  | ⟨4, _⟩ => ⟨1, 4⟩

/-- The `5 × 5` circulant matrix over `GF(25)` yielding a Hermitian self-dual `[10, 5, 6]_{25}`
MDS code. -/
def mat5GF25 : Matrix (Fin 5) (Fin 5) (QuadExt 5 2) :=
  Matrix.of fun i j => row5GF25 (j - i)

theorem mat5GF25_unitary :
    ∀ i j : Fin 5, ∑ l : Fin 5, mat5GF25 i l * (mat5GF25 j l).conj = if i = j then -1 else 0 := by
  decide

theorem mat5GF25_mds : allSubmatrixDetNeZero mat5GF25 = true := by
  decide

/-! ### Explicit Hermitian self-dual `[10, 5, 6]_{49}` MDS code for `AME(10, 7)` and `AME(9, 7)` -/

/-- `3` is a non-square in `ZMod 7`, so `QuadExt 7 3 ≅ GF(49)`. -/
theorem zmod7_nonSquare_three : ∀ a : ZMod 7, a * a ≠ (3 : ZMod 7) := by decide

/-- First row of the palindromic circulant Hermitian-unitary `5 × 5` MDS matrix over
`GF(49) = QuadExt 7 3`. -/
def row5GF49 : Fin 5 → QuadExt 7 3
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨4, 2⟩
  | ⟨2, _⟩ => ⟨1, 2⟩
  | ⟨3, _⟩ => ⟨4, 2⟩
  | ⟨4, _⟩ => ⟨1, 0⟩

/-- The `5 × 5` circulant matrix over `GF(49)` yielding a Hermitian self-dual `[10, 5, 6]_{49}`
MDS code. -/
def mat5GF49 : Matrix (Fin 5) (Fin 5) (QuadExt 7 3) :=
  Matrix.of fun i j => row5GF49 (j - i)

theorem mat5GF49_unitary :
    ∀ i j : Fin 5, ∑ l : Fin 5, mat5GF49 i l * (mat5GF49 j l).conj = if i = j then -1 else 0 := by
  decide

theorem mat5GF49_mds : allSubmatrixDetNeZero mat5GF49 = true := by
  decide

end QuditStabAME

namespace QCode

/-! ### Existence of `AME(10, 3)`, `AME(9, 3)`, complete `n ≤ 10` qutrit classification, and
`AME(8, 5)` -/

/-- **Existence of `AME(10, 3)` (`[[10, 0, 6]]_3`)** (Rains 1999; Helwig 2013; Huber–Grassl 2020):
the 10-qutrit absolutely maximally entangled state exists, constructed from a circulant Hermitian
self-dual `[10, 5, 6]_9` MDS code over `GF(9)`. -/
theorem exists_ame_ten_qutrit :
    ∃ Q : QCode (Fin 10 → ZMod 3), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSymp_ten_qutrit
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 3) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(9, 3)` (`[[9, 0, 5]]_3`)** (Helwig 2013; Huber–Grassl 2020): the 9-qutrit
absolutely maximally entangled state exists, obtained by computational-basis measurement reduction
of `AME(10, 3)`. -/
theorem exists_ame_nine_qutrit :
    ∃ Q : QCode (Fin 9 → ZMod 3), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSymp_ten_qutrit
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    QuditStabCode.exists_selfDualSymp_pred (d' := 5) (by omega) W hiso hdim hwt
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 3) W' hiso'
    (by simpa using hdim') hwt'

/-- **Complete classification of qutrit `AME(n, 3)` states for all `1 ≤ n ≤ 10`**: a pure
`n`-qutrit AME state exists for `1 ≤ n ≤ 10` if and only if `n ≠ 8` (combining graph-state
constructions for `n ≤ 7`, the LP/shadow nonexistence of `AME(8, 3)`, and the `[[10, 0, 6]]_3`
and `[[9, 0, 5]]_3` stabilizer states). -/
theorem exists_ame_qutrit_le_ten_iff {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    (∃ Q : QCode (Fin n → ZMod 3), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) ↔ n ≠ 8 := by
  constructor
  · rintro ⟨Q, hK, hp⟩ rfl
    have h := QCode.qutrit_ame_card_bounds (ι := Fin 8) (Q := Q) hK (by simpa using hp)
    simp at h
  · intro hne8
    by_cases hle6 : n ≤ 6
    · exact (QCode.exists_ame_le_six_iff (d := 3) hn1 hle6 (by omega)).2 (Or.inr (by omega))
    · have hcases : n = 7 ∨ n = 9 ∨ n = 10 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact QCode.exists_ame_seven_of_odd (d := 3) (by decide)
      · exact exists_ame_nine_qutrit
      · exact exists_ame_ten_qutrit

/-- **Existence of `AME(8, 5)` (`[[8, 0, 5]]_5`)** (Grassl–Rötteler 2015; Huber–Grassl 2020): the
8-ququint absolutely maximally entangled state exists, constructed from a bordered-circulant
Hermitian self-dual `[8, 4, 5]_{25}` MDS code over `GF(25)`. -/
theorem exists_ame_eight_ququint :
    ∃ Q : QCode (Fin 8 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSymp_of_hermitianUnitaryMDS QuditStabAME.zmod5_nonSquare_two
      QuditStabAME.mat4GF25 QuditStabAME.mat4GF25_unitary QuditStabAME.mat4GF25_mds
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 5) W hiso
    (by simpa using hdim) hwt

private theorem exists_ame_eight_cast {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin 8 → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5) :
    ∃ Q : QCode (Fin 8 → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  subst h; exact hQ

private theorem exists_ame_eight_of_primePow_factors_ge_five_aux (d : ℕ) :
    ∀ [NeZero d],
      (∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) →
      ∃ Q : QCode (Fin 8 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero =>
    intro h0 _
    exact absurd rfl (NeZero.ne 0)
  | prime_pow p e hp =>
    intro hpe hfac
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact exists_ame_eight_cast (pow_zero p).symm
        (QCode.exists_ame_of_primePow_factors_ge (n := 8) (d := 1) fun q hq hq1 =>
          absurd hq1 hq.not_dvd_one)
    · have hdvd : p ∣ p ^ e := dvd_pow_self p he.ne'
      have hge5 : 5 ≤ p ^ e := by
        have h := hfac p hp hdvd
        rwa [hp.factorization_pow, Finsupp.single_eq_same] at h
      by_cases hge7 : 7 ≤ p ^ e
      · exact QCode.exists_ame_of_primePow_ge (n := 8) hp he (by omega)
      · have hpe5 : p ^ e = 5 := by
          have hne6 : p ^ e ≠ 6 := fun h6 => by
            have h2 : 2 ∣ p ^ e := by omega
            have h3 : 3 ∣ p ^ e := by omega
            have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
              (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
            have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
              (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
            omega
          omega
        exact exists_ame_eight_cast hpe5.symm exists_ame_eight_ququint
  | coprime a b ha hb hab iha ihb =>
    intro _ hfac
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hfa : ∀ p : ℕ, p.Prime → p ∣ a → 5 ≤ p ^ (a.factorization p) := by
      intro p hp hpa
      have h := hfac p hp (dvd_mul_of_dvd_left hpa b)
      have hnotb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotb
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfb0, add_zero] at h
      exact h
    have hfb : ∀ p : ℕ, p.Prime → p ∣ b → 5 ≤ p ^ (b.factorization p) := by
      intro p hp hpb
      have h := hfac p hp (dvd_mul_of_dvd_right hpb a)
      have hnota : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfa0, zero_add] at h
      exact h
    exact QCode.exists_isQuditPure_mul (iha hfa) (ihb hfb)

/-- **Composite existence of `AME(8, d)`**: an 8-qudit `AME(8, d)` state exists for every positive
integer `d` whose prime-power factors `p ^ e ∥ d` are all at least `5` (combining `AME(8, 5)`,
extended Reed–Solomon `AME(8, q)` for prime powers `q ≥ 7`, and tensor closure). -/
theorem exists_ame_eight_of_primePow_factors_ge_five {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 8 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  exists_ame_eight_of_primePow_factors_ge_five_aux d hfac

/-- **Existence of `AME(10, 5)` (`[[10, 0, 6]]_5`)**: constructed from a circulant Hermitian
self-dual `[10, 5, 6]_{25}` MDS code over `GF(25)`. -/
theorem exists_ame_ten_ququint :
    ∃ Q : QCode (Fin 10 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSymp_of_hermitianUnitaryMDS QuditStabAME.zmod5_nonSquare_two
      QuditStabAME.mat5GF25 QuditStabAME.mat5GF25_unitary QuditStabAME.mat5GF25_mds
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 5) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(9, 5)` (`[[9, 0, 5]]_5`)**: obtained by puncturing `AME(10, 5)`. -/
theorem exists_ame_nine_ququint :
    ∃ Q : QCode (Fin 9 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSymp_of_hermitianUnitaryMDS QuditStabAME.zmod5_nonSquare_two
      QuditStabAME.mat5GF25 QuditStabAME.mat5GF25_unitary QuditStabAME.mat5GF25_mds
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    QuditStabCode.exists_selfDualSymp_pred (d' := 5) (by omega) W hiso hdim hwt
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 5) W' hiso'
    (by simpa using hdim') hwt'

/-- **Existence of `AME(10, 7)` (`[[10, 0, 6]]_7`)**: constructed from a palindromic circulant
Hermitian self-dual `[10, 5, 6]_{49}` MDS code over `GF(49)`. -/
theorem exists_ame_ten_qusept :
    ∃ Q : QCode (Fin 10 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSymp_of_hermitianUnitaryMDS QuditStabAME.zmod7_nonSquare_three
      QuditStabAME.mat5GF49 QuditStabAME.mat5GF49_unitary QuditStabAME.mat5GF49_mds
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 7) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(9, 7)` (`[[9, 0, 5]]_7`)**: obtained by puncturing `AME(10, 7)`. -/
theorem exists_ame_nine_qusept :
    ∃ Q : QCode (Fin 9 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ :=
    QuditStabAME.exists_selfDualSymp_of_hermitianUnitaryMDS QuditStabAME.zmod7_nonSquare_three
      QuditStabAME.mat5GF49 QuditStabAME.mat5GF49_unitary QuditStabAME.mat5GF49_mds
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    QuditStabCode.exists_selfDualSymp_pred (d' := 5) (by omega) W hiso hdim hwt
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 7) W' hiso'
    (by simpa using hdim') hwt'

private theorem exists_ame_n_cast {n d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin n → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) :
    ∃ Q : QCode (Fin n → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  subst h; exact hQ

private theorem exists_ame_nine_of_not_two_four_aux (d : ℕ) :
    ∀ [NeZero d],
      (∀ p : ℕ, p.Prime → p ∣ d → p ^ (d.factorization p) ≠ 2 ∧ p ^ (d.factorization p) ≠ 4) →
      ∃ Q : QCode (Fin 9 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero =>
    intro h0 _
    exact absurd rfl (NeZero.ne 0)
  | prime_pow p e hp =>
    intro hpe hfac
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact exists_ame_n_cast (n := 9) (pow_zero p).symm
        (QCode.exists_ame_of_primePow_factors_ge (n := 9) (d := 1) fun q hq hq1 =>
          absurd hq1 hq.not_dvd_one)
    · have hdvd : p ∣ p ^ e := dvd_pow_self p he.ne'
      have hne24 : p ^ e ≠ 2 ∧ p ^ e ≠ 4 := by
        have h := hfac p hp hdvd
        rwa [hp.factorization_pow, Finsupp.single_eq_same] at h
      by_cases hge8 : 8 ≤ p ^ e
      · exact QCode.exists_ame_of_primePow_ge (n := 9) hp he (by omega)
      · have h2le : 2 ≤ p ^ e := by
          have := hp.two_le
          have := Nat.le_self_pow he.ne' p
          omega
        have hne6 : p ^ e ≠ 6 := fun h6 => by
          have h2 : 2 ∣ p ^ e := by omega
          have h3 : 3 ∣ p ^ e := by omega
          have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
          have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
          omega
        have hcases : p ^ e = 3 ∨ p ^ e = 5 ∨ p ^ e = 7 := by omega
        rcases hcases with h3 | h5 | h7
        · exact exists_ame_n_cast (n := 9) h3.symm exists_ame_nine_qutrit
        · exact exists_ame_n_cast (n := 9) h5.symm exists_ame_nine_ququint
        · exact exists_ame_n_cast (n := 9) h7.symm exists_ame_nine_qusept
  | coprime a b ha hb hab iha ihb =>
    intro _ hfac
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hfa : ∀ p : ℕ, p.Prime → p ∣ a →
        p ^ (a.factorization p) ≠ 2 ∧ p ^ (a.factorization p) ≠ 4 := by
      intro p hp hpa
      have h := hfac p hp (dvd_mul_of_dvd_left hpa b)
      have hnotb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotb
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfb0, add_zero] at h
      exact h
    have hfb : ∀ p : ℕ, p.Prime → p ∣ b →
        p ^ (b.factorization p) ≠ 2 ∧ p ^ (b.factorization p) ≠ 4 := by
      intro p hp hpb
      have h := hfac p hp (dvd_mul_of_dvd_right hpb a)
      have hnota : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfa0, zero_add] at h
      exact h
    exact QCode.exists_isQuditPure_mul (iha hfa) (ihb hfb)

/-- **Existence of `AME(9, d)` for every `d` with `Odd d ∨ 8 ∣ d`**: combines `AME(9, 3)`,
`AME(9, 5)`, `AME(9, 7)`, extended Reed–Solomon `AME(9, q)` for prime powers `q ≥ 8`, and
tensor closure. -/
theorem exists_ame_nine_of_odd_or_dvd_eight {d : ℕ} [NeZero d] (hd : Odd d ∨ 8 ∣ d) :
    ∃ Q : QCode (Fin 9 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  refine exists_ame_nine_of_not_two_four_aux d fun p hp hpd => ?_
  have hnot2pow : ∀ k : ℕ, k ≤ 4 → k ≠ 0 → 2 ∣ k → p ^ (d.factorization p) ≠ k := by
    intro k hk4 hk0 h2k heq
    have h2p : p = 2 := by
      have : 2 ∣ p ^ (d.factorization p) := heq ▸ h2k
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this)).symm
    subst h2p
    rcases hd with hodd | h8
    · have hmod := Nat.odd_iff.1 hodd
      have hdvd := Nat.dvd_iff_mod_eq_zero.1 hpd
      omega
    · have h3le : 3 ≤ d.factorization 2 := by
        have h23 : 2 ^ 3 ∣ d := by simpa using h8
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne d)).1 h23
      have : 8 ≤ 2 ^ d.factorization 2 := le_trans (by decide : 8 ≤ 2 ^ 3)
        (Nat.pow_le_pow_right (by omega) h3le)
      omega
  exact ⟨hnot2pow 2 (by omega) (by omega) (by decide),
    hnot2pow 4 (by omega) (by omega) (by decide)⟩

/-- **`AME(9, d)` exists for every odd `d ≥ 1`** (in particular every odd `d ≥ 3`). -/
theorem exists_ame_nine_of_odd {d : ℕ} [NeZero d] (hd : Odd d) :
    ∃ Q : QCode (Fin 9 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  exists_ame_nine_of_odd_or_dvd_eight (Or.inl hd)

private theorem exists_ame_ten_of_not_two_four_eight_aux (d : ℕ) :
    ∀ [NeZero d],
      (∀ p : ℕ, p.Prime → p ∣ d →
        p ^ (d.factorization p) ≠ 2 ∧ p ^ (d.factorization p) ≠ 4 ∧
          p ^ (d.factorization p) ≠ 8) →
      ∃ Q : QCode (Fin 10 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero =>
    intro h0 _
    exact absurd rfl (NeZero.ne 0)
  | prime_pow p e hp =>
    intro hpe hfac
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact exists_ame_n_cast (n := 10) (pow_zero p).symm
        (QCode.exists_ame_of_primePow_factors_ge (n := 10) (d := 1) fun q hq hq1 =>
          absurd hq1 hq.not_dvd_one)
    · have hdvd : p ∣ p ^ e := dvd_pow_self p he.ne'
      have hne : p ^ e ≠ 2 ∧ p ^ e ≠ 4 ∧ p ^ e ≠ 8 := by
        have h := hfac p hp hdvd
        rwa [hp.factorization_pow, Finsupp.single_eq_same] at h
      by_cases hge9 : 9 ≤ p ^ e
      · exact QCode.exists_ame_of_primePow_ge (n := 10) hp he (by omega)
      · have h2le : 2 ≤ p ^ e := by
          have := hp.two_le
          have := Nat.le_self_pow he.ne' p
          omega
        have hne6 : p ^ e ≠ 6 := fun h6 => by
          have h2 : 2 ∣ p ^ e := by omega
          have h3 : 3 ∣ p ^ e := by omega
          have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
          have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
          omega
        have hcases : p ^ e = 3 ∨ p ^ e = 5 ∨ p ^ e = 7 := by omega
        rcases hcases with h3 | h5 | h7
        · exact exists_ame_n_cast (n := 10) h3.symm exists_ame_ten_qutrit
        · exact exists_ame_n_cast (n := 10) h5.symm exists_ame_ten_ququint
        · exact exists_ame_n_cast (n := 10) h7.symm exists_ame_ten_qusept
  | coprime a b ha hb hab iha ihb =>
    intro _ hfac
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hfa : ∀ p : ℕ, p.Prime → p ∣ a →
        p ^ (a.factorization p) ≠ 2 ∧ p ^ (a.factorization p) ≠ 4 ∧
          p ^ (a.factorization p) ≠ 8 := by
      intro p hp hpa
      have h := hfac p hp (dvd_mul_of_dvd_left hpa b)
      have hnotb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotb
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfb0, add_zero] at h
      exact h
    have hfb : ∀ p : ℕ, p.Prime → p ∣ b →
        p ^ (b.factorization p) ≠ 2 ∧ p ^ (b.factorization p) ≠ 4 ∧
          p ^ (b.factorization p) ≠ 8 := by
      intro p hp hpb
      have h := hfac p hp (dvd_mul_of_dvd_right hpb a)
      have hnota : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfa0, zero_add] at h
      exact h
    exact QCode.exists_isQuditPure_mul (iha hfa) (ihb hfb)

/-- **Existence of `AME(10, d)` for every `d` with `Odd d ∨ 16 ∣ d`**: combines `AME(10, 3)`,
`AME(10, 5)`, `AME(10, 7)`, extended Reed–Solomon `AME(10, q)` for prime powers `q ≥ 9`, and
tensor closure. -/
theorem exists_ame_ten_of_odd_or_dvd_sixteen {d : ℕ} [NeZero d] (hd : Odd d ∨ 16 ∣ d) :
    ∃ Q : QCode (Fin 10 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  refine exists_ame_ten_of_not_two_four_eight_aux d fun p hp hpd => ?_
  have hnot2pow : ∀ k : ℕ, k ≤ 8 → k ≠ 0 → 2 ∣ k → p ^ (d.factorization p) ≠ k := by
    intro k hk8 hk0 h2k heq
    have h2p : p = 2 := by
      have : 2 ∣ p ^ (d.factorization p) := heq ▸ h2k
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this)).symm
    subst h2p
    rcases hd with hodd | h16
    · have hmod := Nat.odd_iff.1 hodd
      have hdvd := Nat.dvd_iff_mod_eq_zero.1 hpd
      omega
    · have h4le : 4 ≤ d.factorization 2 := by
        have h24 : 2 ^ 4 ∣ d := by simpa using h16
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne d)).1 h24
      have : 16 ≤ 2 ^ d.factorization 2 := le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by omega) h4le)
      omega
  exact ⟨hnot2pow 2 (by omega) (by omega) (by decide),
    hnot2pow 4 (by omega) (by omega) (by decide),
    hnot2pow 8 (by omega) (by omega) (by decide)⟩

/-- **`AME(10, d)` exists for every odd `d ≥ 1`** (in particular every odd `d ≥ 3`). -/
theorem exists_ame_ten_of_odd {d : ℕ} [NeZero d] (hd : Odd d) :
    ∃ Q : QCode (Fin 10 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  exists_ame_ten_of_odd_or_dvd_sixteen (Or.inl hd)

end QCode
