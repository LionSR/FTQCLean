/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Levels157Threshold
import FTQCLean.FT.Hamiltonian.Model.MixedBath
import FTQCLean.FT.Hamiltonian.Universal.Family
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Purifying the bath of a family of fault-path operators

The fault-path expansion of Lemma 15.7 (Gottesman, p. 312) is that of the noise after the state of
the bath is purified: a mixed state `∑ i, w i |h i⟩⟨h i|` of the bath is the pure state
`∑ i, √(w i) h i ⊗ |i⟩` of the bath with a further system on which nothing acts. This file enlarges
the bath of a family of operators by such a system, with an orthonormal basis indexed by any type
`ι`: the enlarged bath is the space of square-summable families `ι → H`, and every operator acts
on the members of the family one by one. The enlarged family performs the ideal circuit outside
the same fault paths and has the same rate, and from the purified state it has the outcome
distribution of the mixed state.

## Main definitions

* `QHam.PureBath`: the bath with a purifying system.
* `QHam.ampl`: an operator from the bath to the computer and the bath, acting as the identity on
  the purifying system.
* `QHam.BathMixture.purify`: the purification of a mixed state of the bath.

## Main statements

* `QHam.norm_ampl_le`, `QHam.ampl_sum`: the enlarged operator has at most the norm, and
  enlarging commutes with sums.
* `QHam.ampl_mem_span`: the enlarged operator has its values in the span of the same amplitude
  vectors of the computer.
* `QHam.BathMixture.outDistQ_ampl_purify`, `QHam.BathMixture.norm_sq_ampl_purify`: from the
  purified state the enlarged operator gives the outcome distribution and the squared norm averaged
  over the mixed state.
* `QHam.IsFaultFamily.ampl`, `QHam.IsFFFaultFamily.ampl`: **the enlarged family of fault-path
  operators is again a family of fault-path operators with the same rate.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3: Definition 15.2 (p. 308), Lemma 15.7 (p. 312), eqs. (15.59)-(15.61).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower

/-! ### The enlarged bath -/

/-- **The bath `H` with a purifying system** with an orthonormal basis indexed by `ι`: the
square-summable families of vectors of `H`. -/
abbrev PureBath (ι : Type) (H : Type*) [NormedAddCommGroup H] : Type _ :=
  lp (fun _ : ι => H) 2

section Norm

variable {ι : Type} {E : Type*} [NormedAddCommGroup E]

/-- The squared norms of the members of a square-summable family sum to its squared norm. -/
theorem hasSum_sq_pureBath (f : PureBath ι E) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa using h

/-- A family of vectors with summable squared norms is square-summable. -/
theorem memℓp_two_of_summable {f : ι → E} (h : Summable fun i => ‖f i‖ ^ 2) :
    Memℓp (E := fun _ : ι => E) f 2 :=
  memℓp_gen (by simpa using h)

end Norm

/-- A combination of the amplitude vectors in `S` tensored with a vector of the bath is a
combination of products of vectors in `S` with vectors of the bath. -/
theorem tensV_mem_span {X : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (X → ℂ)} {ζ : X → ℂ} (hζ : ζ ∈ Submodule.span ℂ S) (h : H) :
    tensV ζ h ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
  induction hζ using Submodule.span_induction with
  | mem ξ hξ => exact Submodule.subset_span ⟨ξ, hξ, h, rfl⟩
  | zero =>
    have e : tensV (0 : X → ℂ) h = 0 := by
      ext p
      simp [tensV_apply]
    rw [e]
    exact zero_mem _
  | add ξ ξ' _ _ h1 h2 =>
    have e : tensV (ξ + ξ') h = tensV ξ h + tensV ξ' h := by
      ext p
      simp [tensV_apply, add_smul]
    rw [e]
    exact add_mem h1 h2
  | smul c ξ _ h1 =>
    have e : tensV (c • ξ) h = c • tensV ξ h := by
      ext p
      simp [tensV_apply, mul_smul]
    rw [e]
    exact Submodule.smul_mem _ c h1

/-- A linear map that fixes the amplitude vectors in `S` fixes the combinations of their products
with vectors of the bath. -/
theorem liftH_eq_self {X : Type} [Fintype X] [DecidableEq X] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Set (X → ℂ)} {D : (X → ℂ) →ₗ[ℂ] (X → ℂ)}
    (hD : ∀ ξ ∈ S, D ξ = ξ) {Ψ : StateSp X H}
    (hΨ : Ψ ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h}) : liftH D Ψ = Ψ := by
  induction hΨ using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ξ, hξ, h, rfl⟩ := hw
    rw [liftH_tensV, hD ξ hξ]
  | zero => exact liftH_zero D
  | add Ψ Ψ' _ _ h h' => rw [liftH_add, h, h']
  | smul c Ψ _ h => rw [liftH_smul, h]

section Ampl

variable {ι X : Type} [Fintype X] {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [Fintype X] in
/-- The components of an operator applied to the members of a square-summable family are
square-summable. -/
theorem summable_ampl [Finite X] (W : H₀ →L[ℂ] StateSp X H) (f : PureBath ι H₀) (x : X) :
    Summable fun i => ‖W (f i) x‖ ^ 2 := by
  cases nonempty_fintype X
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((hasSum_sq_pureBath f).summable.mul_left (‖W‖ ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ x).trans (W.le_opNorm _)) 2

/-- **An operator from the bath to the computer and the bath, on the bath with a purifying
system**: it acts on every member of the family. -/
noncomputable def amplₗ (ι : Type) (W : H₀ →L[ℂ] StateSp X H) :
    PureBath ι H₀ →ₗ[ℂ] StateSp X (PureBath ι H) where
  toFun f := WithLp.toLp 2 fun x =>
    ⟨fun i => W (f i) x, memℓp_two_of_summable (summable_ampl W f x)⟩
  map_add' f f' := by
    ext x i
    change W ((f + f') i) x = W (f i) x + W (f' i) x
    rw [lp.coeFn_add, Pi.add_apply, map_add, PiLp.add_apply]
  map_smul' c f := by
    ext x i
    change W ((c • f) i) x = c • W (f i) x
    rw [lp.coeFn_smul, Pi.smul_apply, map_smul, PiLp.smul_apply]

theorem amplₗ_apply (W : H₀ →L[ℂ] StateSp X H) (f : PureBath ι H₀) (x : X) (i : ι) :
    amplₗ ι W f x i = W (f i) x := rfl

/-- The squared norm of the enlarged operator at a family is the sum of the squared norms at its
members. -/
theorem hasSum_sq_amplₗ (W : H₀ →L[ℂ] StateSp X H) (f : PureBath ι H₀) :
    HasSum (fun i => ‖W (f i)‖ ^ 2) (‖amplₗ ι W f‖ ^ 2) := by
  have h := hasSum_sum fun x (_ : x ∈ univ) => hasSum_sq_pureBath (amplₗ ι W f x)
  rw [PiLp.norm_sq_eq_of_L2]
  refine h.congr_fun ?_
  intro i
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- **An operator from the bath to the computer and the bath, on the bath with a purifying
system**, `W ⊗ 1`. -/
noncomputable def ampl (ι : Type) (W : H₀ →L[ℂ] StateSp X H) :
    PureBath ι H₀ →L[ℂ] StateSp X (PureBath ι H) :=
  (amplₗ ι W).mkContinuous ‖W‖ fun f => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow]
    refine hasSum_le (fun i => ?_) (hasSum_sq_amplₗ W f)
      ((hasSum_sq_pureBath f).mul_left (‖W‖ ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm _) 2

theorem ampl_apply (W : H₀ →L[ℂ] StateSp X H) (f : PureBath ι H₀) (x : X) (i : ι) :
    ampl ι W f x i = W (f i) x := rfl

/-- **Enlarging the bath does not increase the norm.** -/
theorem norm_ampl_le (W : H₀ →L[ℂ] StateSp X H) : ‖ampl ι W‖ ≤ ‖W‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- The squared norm of the enlarged operator at a family is the sum of the squared norms at its
members. -/
theorem hasSum_sq_ampl (W : H₀ →L[ℂ] StateSp X H) (f : PureBath ι H₀) :
    HasSum (fun i => ‖W (f i)‖ ^ 2) (‖ampl ι W f‖ ^ 2) :=
  hasSum_sq_amplₗ W f

/-- **Enlarging the bath commutes with sums.** -/
theorem ampl_sum {K : Type*} (s : Finset K) (W : K → H₀ →L[ℂ] StateSp X H) :
    ampl ι (∑ k ∈ s, W k) = ∑ k ∈ s, ampl ι (W k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext f x i
    rw [sum_empty, sum_empty, ampl_apply]
    simp
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk, ← ih]
    ext f x i
    rw [ampl_apply, _root_.add_apply, _root_.add_apply, PiLp.add_apply, PiLp.add_apply,
      lp.coeFn_add, Pi.add_apply, ampl_apply, ampl_apply]

/-- **Enlarging the bath keeps the ideal operation of the computer**: if the values of `W` are
combinations of products of amplitude vectors in `S` with vectors of the bath, so are those of the
enlarged operator. -/
theorem ampl_mem_span {S : Set (X → ℂ)} {W : H₀ →L[ℂ] StateSp X H}
    (hW : ∀ h₀, W h₀ ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h})
    (f : PureBath ι H₀) :
    ampl ι W f ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : PureBath ι H, w = tensV ξ h} := by
  classical
  obtain ⟨P, hP⟩ := (Submodule.span ℂ S).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  set D : (X → ℂ) →ₗ[ℂ] (X → ℂ) := (Submodule.span ℂ S).subtype ∘ₗ P with hD
  have hDS : ∀ ξ ∈ S, D ξ = ξ := fun ξ hξ =>
    congrArg Subtype.val (LinearMap.congr_fun hP ⟨ξ, Submodule.subset_span hξ⟩)
  have e : ampl ι W f = ∑ x, tensV (D (Pi.single x 1)) (ampl ι W f x) := by
    ext y i
    rw [sum_apply_X, lp.coeFn_sum, Finset.sum_apply, ampl_apply, ← liftH_eq_self hDS (hW (f i)),
      liftH_apply]
    exact sum_congr rfl fun x _ => rfl
  rw [e]
  exact Submodule.sum_mem _ fun x _ => tensV_mem_span (P (Pi.single x 1)).property _

/-- **An enlarged locally bounded family is locally bounded with the same rates.** -/
theorem isLocallyBounded_ampl {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    {W : Finset Loc → H₀ →L[ℂ] StateSp X H} {p : Loc → ℝ} (hW : IsLocallyBounded W p) :
    IsLocallyBounded (fun Φ => ampl ι (W Φ)) p := fun S => by
  rw [← ampl_sum]
  exact (norm_ampl_le _).trans (hW S)

end Ampl

/-! ### The purification of a mixed state -/

namespace BathMixture

variable {ι : Type} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  (ρ : BathMixture H₀ ι)

/-- The squared norms of the members of the purification are the weights. -/
theorem norm_sq_smul_vec (i : ι) : ‖((√(ρ.w i) : ℝ) : ℂ) • ρ.vec i‖ ^ 2 = ρ.w i := by
  rw [norm_smul, ρ.norm_vec, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (ρ.w_nonneg i)]

/-- **The purification** `∑ i, √(w i) h i ⊗ |i⟩` of a mixed state of the bath, a vector of the bath
with a purifying system. -/
noncomputable def purify : PureBath ι H₀ :=
  ⟨fun i => ((√(ρ.w i) : ℝ) : ℂ) • ρ.vec i, memℓp_two_of_summable (by
    simpa only [ρ.norm_sq_smul_vec] using ρ.hasSum_w.summable)⟩

theorem purify_apply (i : ι) : ρ.purify i = ((√(ρ.w i) : ℝ) : ℂ) • ρ.vec i := rfl

/-- The purification is a unit vector. -/
theorem norm_purify : ‖ρ.purify‖ = 1 := by
  have h := hasSum_sq_pureBath ρ.purify
  simp only [purify_apply, ρ.norm_sq_smul_vec] at h
  have h1 := h.unique ρ.hasSum_w
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

variable {X : Type} [Fintype X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The squared norm of a component of the enlarged operator at the purification is the average of
the squared norms of the components at the pure states. -/
theorem norm_sq_ampl_purify_apply (W : H₀ →L[ℂ] StateSp X H) (x : X) :
    HasSum (fun i => ρ.w i * ‖W (ρ.vec i) x‖ ^ 2) (‖ampl ι W ρ.purify x‖ ^ 2) := by
  refine (hasSum_sq_pureBath (ampl ι W ρ.purify x)).congr_fun fun i => ?_
  rw [ampl_apply, purify_apply, map_smul, PiLp.smul_apply, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ρ.w_nonneg i)]

/-- **From the purified state the enlarged operator gives the outcome distribution of the mixed
state.** -/
theorem outDistQ_ampl_purify {Rc : Type} [DecidableEq Rc] (g : X → Rc)
    (W : H₀ →L[ℂ] StateSp X H) :
    outDistQ g (ampl ι W ρ.purify) = ρ.law fun h => outDistQ g (W h) := by
  funext o
  have h := hasSum_sum fun x (_ : x ∈ univ.filter fun p => g p = o) =>
    ρ.norm_sq_ampl_purify_apply W x
  simp only [← mul_sum] at h
  exact h.tsum_eq.symm

/-- **From the purified state the enlarged operator has the squared norm averaged over the mixed
state.** -/
theorem norm_sq_ampl_purify (W : H₀ →L[ℂ] StateSp X H) :
    ‖ampl ι W ρ.purify‖ ^ 2 = ρ.avg fun h => ‖W h‖ ^ 2 := by
  have h := hasSum_sum fun x (_ : x ∈ (univ : Finset X)) => ρ.norm_sq_ampl_purify_apply W x
  simp only [← mul_sum, ← PiLp.norm_sq_eq_of_L2] at h
  exact h.tsum_eq.symm

/-- The enlarged operator is normalized at the purification if the squared norm averaged over the
mixed state is one. -/
theorem norm_ampl_purify_eq_one {W : H₀ →L[ℂ] StateSp X H}
    (h : ρ.avg (fun h => ‖W h‖ ^ 2) = 1) : ‖ampl ι W ρ.purify‖ = 1 := by
  rw [← ρ.norm_sq_ampl_purify] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

end BathMixture

/-! ### Families of fault-path operators on the enlarged bath -/

section Families

variable {ι : Type} {Out : Type} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A family of fault-path operators with a purifying system added to the bath** is a family of
fault-path operators with the same rate. -/
theorem IsFaultFamily.ampl {D : STower.Circuit Out}
    {W : Finset D.L → H₀ →L[ℂ] StateSp (Cfg D.L D.Q) H} {p : ℝ} (hW : IsFaultFamily D W p) :
    IsFaultFamily D (fun Φ => QHam.ampl ι (W Φ)) p :=
  ⟨fun Φ f => ampl_mem_span (hW.mem Φ) f, isLocallyBounded_ampl hW.bound⟩

/-- Enlarging the bath commutes with the feed-forward of the controller. -/
theorem ffFam_ampl {A : FCircuit Out} (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (Φ : Finset lv.B.L) :
    ffFam lv g (fun κ Φ => ampl ι (W κ Φ)) Φ = ampl ι (ffFam lv g W Φ) := by
  ext f x i
  rw [ffFam_apply, ampl_apply, ampl_apply, ffFam_apply]

/-- The total operator with feed-forward of the enlarged family is the enlarged total operator. -/
theorem sum_ffFam_ampl {A : FCircuit Out} (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H) :
    ∑ Φ, ffFam lv g (fun κ Φ => ampl ι (W κ Φ)) Φ = ampl ι (∑ Φ, ffFam lv g W Φ) := by
  rw [ampl_sum]
  exact sum_congr rfl fun Φ _ => ffFam_ampl lv g W Φ

/-- **A family of fault-path operators with feed-forward, with a purifying system added to the
bath**, is a family of fault-path operators with the same rates. -/
theorem IsFFFaultFamily.ampl {A : FCircuit Out} {lv : ILevel A} {φ : (lv.B.Q → F2) → ℂ}
    {W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H}
    {p : lv.B.L → ℝ} (hW : IsFFFaultFamily lv φ W p) :
    IsFFFaultFamily lv φ (fun κ Φ => QHam.ampl ι (W κ Φ)) p := by
  refine ⟨fun κ Φ f => ampl_mem_span (hW.mem κ Φ) f, fun g hc => ?_⟩
  have h := isLocallyBounded_ampl (ι := ι) (hW.bound g hc)
  rwa [← funext fun Φ => ffFam_ampl lv g W Φ] at h

end Families

end QHam
