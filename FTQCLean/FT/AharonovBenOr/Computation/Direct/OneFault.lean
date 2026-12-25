/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Pass
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Restore
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# One fault in the recovery with doubled syndromes

A correction with two syndromes keeps the words supported in its code up to damage at one site, and
so does the complete recovery of the polynomial code. The site depends only on the faulty gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]

local notation "κ" => ZMod p
local notation "Wd" => (I → ZMod p)
local notation "G₁" => polynomialAlphabet p
local notation "∅ₚ" => vacuum p
local notation "Letters" => Layout.many I (cell p)
local notation "Step" => ((forwardMatrix (sumTwo p)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)

variable {C : LinearCode (ZMod p) I} {s : Finset I}

/-- Linear maps that agree on Kronecker products agree. -/
theorem kron_ext {X Y T : Type} [Finite X] [Finite Y]
    {f g : Matrix (X × Y) (X × Y) ℂ →ₗ[ℂ] Matrix T T ℂ}
    (h : ∀ A B, f (A ⊗ₖ B) = g (A ⊗ₖ B)) (R : Matrix (X × Y) (X × Y) ℂ) : f R = g R := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  suffices f = g by rw [this]
  refine Matrix.ext_linearMap _ fun i j => LinearMap.ext_ring ?_
  have := h (Matrix.single i.1 j.1 1) (Matrix.single i.2 j.2 1)
  rw [Matrix.single_kronecker_single, mul_one] at this
  exact this

/-! ### Sources -/

/-- Up to one faulty gate, the words of the source are good outside one site. -/
structure FairSource (C : LinearCode κ I) (P : Program G₁ ∅ₚ ((duo p).many I)) : Prop where
  clean : ∀ φ, P.act 0 φ → ∀ s, Fair C s φ
  fault : ∀ S, P.Spot S → ∃ s : Finset I, s.card ≤ 1 ∧ ∀ φ ∈ S, Fair C s φ

theorem fair_window {φ U : Matrix (I → κ × κ) Unit ℂ} (hU : Fair C ∅ U)
    (h : φ ∈ Window s U) : Fair C s φ := by
  induction h using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨E, hE, rfl⟩ := hφ
    constructor
    · intro y hy
      obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at hy)
      have hyz : ∀ i ∉ s, y i = z i := by
        intro i hi
        by_contra hn
        refine hz ?_
        rw [Matrix.piKronecker_apply, prod_eq_zero (mem_univ i) (by
          rw [hE i hi, Matrix.one_apply_ne hn]), zero_mul]
      refine (hU.1 z (right_ne_zero_of_mul hz)).imp ?_ ?_ <;>
        exact fun ⟨c, hc, ha⟩ => ⟨c, hc, fun i hi =>
          (ha i (notMem_empty i)).trans (by simp only [hyz i hi])⟩
    intro d hd hs y
    let e : Equiv.Perm (I → κ × κ) := Equiv.addRight fun i => (d i, d i)
    have he (z : I → κ × κ) : e z = fun i => ((z i).1 + d i, (z i).2 + d i) := rfl
    rw [← he, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
    refine sum_congr rfl fun z _ => ?_
    rw [show U (e z) () = U z () from hU.2 d hd (by simp) z]
    congr 1
    rw [Matrix.piKronecker_apply, Matrix.piKronecker_apply]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · simp [he, hs i hi]
    rw [hE i hi, Matrix.one_apply, Matrix.one_apply]
    simp [he, Prod.ext_iff]
  | zero => exact ⟨fun _ h => absurd rfl h, fun _ _ _ _ => rfl⟩
  | add φ ψ _ _ h h' =>
    refine ⟨fun y hy => ?_, fun d hd hs y => ?_⟩
    · by_cases hφ : φ y () = 0
      · refine h'.1 y fun hψ => hy ?_
        rw [Matrix.add_apply, hφ, hψ, add_zero]
      exact h.1 y hφ
    rw [Matrix.add_apply, Matrix.add_apply, h.2 d hd hs, h'.2 d hd hs]
  | smul c φ _ h =>
    refine ⟨fun y hy => h.1 y (right_ne_zero_of_mul hy), fun d hd hs y => ?_⟩
    rw [Matrix.smul_apply, Matrix.smul_apply, h.2 d hd hs]

variable [Nonempty I]

theorem FairSource.pad {P : Program G₁ ∅ₚ ((duo p).many I)} (h : FairSource C P) :
    FairSource C (P.seq (delay (duo p) I 0)) := by
  constructor
  · intro φ hφ
    obtain ⟨V, E, hV, hE, rfl⟩ := Program.seq_clean hφ
    rw [delay_exact _ _ E hE, Matrix.one_mul]
    exact h.clean V hV
  intro S hS
  rcases hS.seq with ⟨S', hs, hr⟩ | ⟨S', hs, hr⟩
  · obtain ⟨s, hs, hf⟩ := h.fault S' hs
    refine ⟨s, hs, fun φ hφ => ?_⟩
    obtain ⟨V, hV, E, hE, rfl⟩ := hr φ hφ
    rw [delay_exact _ _ E hE, Matrix.one_mul]
    exact hf V hV
  obtain ⟨j, hj⟩ := delay_spot (J := Unit) _ hs
  refine ⟨{j}, (card_singleton j).le, fun φ hφ => ?_⟩
  obtain ⟨E, hE, V, hV, rfl⟩ := hr φ hφ
  exact fair_window (h.clean V hV ∅) (hj E hE V)

/-- Operators that put a fresh word next to the data. -/
def beside (φ : Matrix (I → κ × κ) Unit ℂ) : Matrix (I → κ × κ × κ) Wd ℂ :=
  ((1 : Matrix Wd Wd ℂ) ⊗ₖ φ).submatrix (Wiring.separate (cell p) (duo p) I).basis
    (Wiring.addRight Letters).basis

omit [Nonempty I] in
theorem beside_apply (φ : Matrix (I → κ × κ) Unit ℂ) (T : Matrix Wd J ℂ) :
    beside φ * T = besideFresh T φ := by
  rw [beside, attach_mul, Matrix.one_mul]

omit [Nonempty I] in
theorem attach_form {β : Type} [Fintype β] {φ : β → Matrix (I → κ × κ) Unit ℂ}
    {K : Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ →ₗ[ℂ] Matrix Wd Wd ℂ}
    {K' : Matrix (Wd × (I → κ × κ)) (Wd × (I → κ × κ)) ℂ →ₗ[ℂ] Matrix (Wd × Unit) (Wd × Unit) ℂ}
    (hK : ∀ R, K R = (K' (R.submatrix (Wiring.separate (cell p) (duo p) I).basis.symm
      (Wiring.separate (cell p) (duo p) I).basis.symm)).submatrix
        (Wiring.addRight Letters).basis (Wiring.addRight Letters).basis)
    (h : ∀ A B, K' (A ⊗ₖ B) = A ⊗ₖ ∑ b, (φ b)ᴴ * B * φ b) (R) :
    K R = ∑ b, (beside (φ b))ᴴ * R * beside (φ b) := by
  let g : Matrix (Wd × (I → κ × κ)) (Wd × (I → κ × κ)) ℂ →ₗ[ℂ]
      Matrix (Wd × Unit) (Wd × Unit) ℂ := ∑ b,
    mulRightLinearMap (Wd × Unit) ℂ ((1 : Matrix Wd Wd ℂ) ⊗ₖ φ b) ∘ₗ
      mulLeftLinearMap (Wd × (I → κ × κ)) ℂ ((1 : Matrix Wd Wd ℂ) ⊗ₖ φ b)ᴴ
  have hg (R) : g R = ∑ b, ((1 : Matrix Wd Wd ℂ) ⊗ₖ φ b)ᴴ * R * ((1 : Matrix Wd Wd ℂ) ⊗ₖ φ b) := by
    simp [g]
  have hKg (R) : K' R = g R := by
    refine kron_ext (fun A B => ?_) R
    rw [h, hg]
    ext u v
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [hK, hKg, hg]
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [beside, Matrix.conjTranspose_submatrix]
  have hR : R = (R.submatrix (Wiring.separate (cell p) (duo p) I).basis.symm
      (Wiring.separate (cell p) (duo p) I).basis.symm).submatrix
        (Wiring.separate (cell p) (duo p) I).basis (Wiring.separate (cell p) (duo p) I).basis := by
    simp
  conv_rhs => rw [hR]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]

theorem delay_pull (n : ℕ) (R : Matrix Wd Wd ℂ) : (delay (cell p) I n).pull R = R := by
  rw [(delay_exact (cell p) n).line.pull (by simp)]
  simp

/-- Without faults a source puts its words next to the data. -/
theorem attach_pull (P : Program G₁ ∅ₚ ((duo p).many I)) :
    ∃ (β : Type) (_ : Fintype β) (φ : β → Matrix (I → κ × κ) Unit ℂ),
      (∀ b, (P.seq (delay (duo p) I 0)).act 0 (φ b)) ∧ ∑ b, (φ b)ᴴ * φ b = 1 ∧
        ∀ R, (attachFresh (cell p) P).pull R = ∑ b, (beside (φ b))ᴴ * R * beside (φ b) := by
  obtain ⟨β, _, φ, hφ, hr, h1⟩ := (P.seq (delay (duo p) I 0)).pull_ops
  exact ⟨β, inferInstance, φ, hφ, h1, attach_form (fun R => Program.pull_route _ _ _ R)
    fun A B => by rw [Program.pull_par, delay_pull, hr]⟩

/-- With one fault, either the data have been damaged at one site before, or the fault lies in the
source. -/
theorem attach_hit (P : Program G₁ ∅ₚ ((duo p).many I)) {K}
    (hK : (attachFresh (cell p) P).Hit K) :
    (∃ F, (delay (cell p) I P.time).Hit F ∧ ∀ R, K R = F ((attachFresh (cell p) P).pull R)) ∨
    ∃ S, (P.seq (delay (duo p) I 0)).Spot S ∧
      ∃ (β : Type) (_ : Fintype β) (φ : β → Matrix (I → κ × κ) Unit ℂ),
        (∀ b, φ b ∈ S) ∧ ∑ b, (φ b)ᴴ * φ b = 1 ∧
          ∀ R, K R = ∑ b, (beside (φ b))ᴴ * R * beside (φ b) := by
  obtain ⟨K', hK', hr⟩ := hK.route
  rcases hK'.par with ⟨F, hF, h⟩ | ⟨F, hF, h⟩
  · refine .inl ⟨F, hF, fun R => ?_⟩
    let thin : Matrix (Wd × Unit) (Wd × Unit) ℂ →ₗ[ℂ] Matrix Wd Wd ℂ :=
      { toFun := fun R =>
          R.submatrix (Wiring.addRight Letters).basis (Wiring.addRight Letters).basis
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hq (A : Matrix Wd Wd ℂ) (B : Matrix Unit Unit ℂ) : thin (A ⊗ₖ B) = B () () • A := by
      ext u v
      exact mul_comm _ _
    have := kron_ext (f := thin ∘ₗ K') (g := F ∘ₗ thin ∘ₗ ((delay (cell p) I P.time).par
      (P.seq (delay (duo p) I 0)) (by rw [delay_time, Program.seq_time, delay_time])).pull)
      fun A B => by
        simp only [LinearMap.comp_apply]
        rw [h, hq, Program.pull_par, delay_pull, hq, map_smul]
    rw [hr, attachFresh, Program.pull_route]
    exact this _
  obtain ⟨S, hS, β, _, φ, hφ, hF', h1⟩ := hF.ops
  exact .inr ⟨S, hS, β, inferInstance, φ, hφ, h1, attach_form hr fun A B => by
    rw [h, delay_pull, hF']⟩

/-! ### The coupling -/

/-- The records after a coupling that is clean outside `s`. -/
def Aligned (s : Finset I) (G : Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ) : Prop :=
  ∀ u v, G u v ≠ 0 → ∀ i ∉ s, u i = sumTwo p (v i)

variable (I p) in
/-- The coupling of the letters of the data with those of a source. -/
abbrev coupling : Program G₁ (((cell p).pair (duo p)).many I) (((cell p).pair (duo p)).many I) :=
  applyAll ((cell p).pair (duo p)) I (sumTwo p)

theorem couple_pull (s : Finset I) :
    ∃ (β : Type) (_ : Fintype β) (G : β → Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ),
      (∀ b, Aligned s (G b)) ∧ (∀ R, (coupling p I).pull R = ∑ b, (G b)ᴴ * R * G b) ∧
        ∀ y : I → Matrix (κ × κ × κ) (κ × κ × κ) ℂ,
          (coupling p I).pull (Matrix.piKronecker y) = Matrix.piKronecker fun i => Stepᴴ * y i *
              Step := by
  obtain ⟨β, _, G, hG, hr, -⟩ := (coupling p I).pull_ops
  refine ⟨β, inferInstance, G, fun b u v h i _ => ?_, hr, ?_⟩
  · obtain ⟨c, hc⟩ := (apply_moves (k := 0) ((cell p).pair (duo p)) (sumTwo p)
      (1 : Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ)).line (hG b)
    rw [Matrix.mul_one, Matrix.mul_one] at hc
    rw [hc, Matrix.smul_apply, Matrix.piKronecker_apply] at h
    by_contra hn
    refine h ?_
    rw [prod_eq_zero (mem_univ i) (by rw [fwd, ite_eq_right hn]), smul_zero]
  exact (local_sites (Program.Batch.assemble_local (t := (reversible _ (sumTwo p)).time)
    (fun _ : I => reversible ((cell p).pair (duo p)) (sumTwo p)) fun _ => rfl)
      (fun _ => forward_gram _) fun _ => reversible_line _ _).1

theorem couple_hit {K} (hK : (coupling p I).Hit K) :
    ∃ j, ∃ (β : Type) (_ : Fintype β) (G : β → Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ),
      (∀ b, Aligned {j} (G b)) ∧ (∀ R, K R = ∑ b, (G b)ᴴ * R * G b) ∧
        ∀ y : I → Matrix (κ × κ × κ) (κ × κ × κ) ℂ, y j = 1 →
          K (Matrix.piKronecker y) = Matrix.piKronecker fun i => Stepᴴ * y i * Step := by
  obtain ⟨S, hS, β, _, G, hG, hr, h1⟩ := hK.ops
  obtain ⟨j, S', -, hj⟩ := (Program.Batch.assemble_local (t := (reversible _ (sumTwo p)).time)
    (fun _ : I => reversible ((cell p).pair (duo p)) (sumTwo p)) fun _ => rfl).spot S hS
  refine ⟨j, β, inferInstance, G, fun b u v h i hi => ?_, hr, fun y hy => ?_⟩
  · obtain ⟨a, ha, -, h'⟩ := hj _ (hG b)
    obtain ⟨c, hc⟩ := reversible_line _ _ _ (ha i fun h => hi (mem_singleton.mpr h))
    by_contra hn
    rw [h', Matrix.piKronecker_apply] at h
    refine h (prod_eq_zero (mem_univ i) ?_)
    rw [hc, Matrix.smul_apply, fwd, ite_eq_right hn, smul_zero]
  have hu : Step * Stepᴴ = 1 := mul_eq_one_comm.mp (forward_gram _)
  have hc (b : β) : Matrix.piKronecker y * G b = G b * Matrix.piKronecker fun i => Stepᴴ * y i *
      Step := by
    obtain ⟨a, ha, -, h'⟩ := hj _ (hG b)
    rw [h', Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    congr 1
    funext i
    by_cases hi : i = j
    · rw [hi, hy, Matrix.one_mul, Matrix.mul_one, forward_gram, Matrix.mul_one]
    obtain ⟨c, hc⟩ := reversible_line _ _ _ (ha i hi)
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu,
      Matrix.one_mul]
  rw [hr, ← Matrix.one_mul (Matrix.piKronecker fun i => Stepᴴ * y i * Step), ← h1, Matrix.sum_mul]
  exact sum_congr rfl fun b _ => by rw [Matrix.mul_assoc, hc, Matrix.mul_assoc]

omit [Nonempty I] in
/-- The heart of the argument: one pass with a good source, a coupling clean outside `s` and
decisions that obey the rule outside `s`. -/
theorem pass_carries (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Wd))
    (hs : s.card ≤ 1) {V : Matrix Wd J ℂ} (hV : SupportedRows C V)
    {β γ : Type} [Fintype β] [Fintype γ] {φ : β → Matrix (I → κ × κ) Unit ℂ}
    (hφ : ∀ b, Fair C s (φ b)) (h1 : ∑ b, (φ b)ᴴ * φ b = 1)
    {G : γ → Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ} (hG : ∀ c, Aligned s (G c))
    {K₁ : Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ →ₗ[ℂ] Matrix Wd Wd ℂ}
    (h₁ : ∀ R, K₁ R = ∑ b, (beside (φ b))ᴴ * R * beside (φ b))
    {K₂ : Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ →ₗ[ℂ]
      Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ}
    (h₂ : ∀ R, K₂ R = ∑ c, (G c)ᴴ * R * G c)
    (h₂' : ∀ y : I → Matrix (κ × κ × κ) (κ × κ × κ) ℂ, (∀ i ∈ s, y i = 1) →
      K₂ (Matrix.piKronecker y) = Matrix.piKronecker fun i => Stepᴴ * y i * Step)
    {K₃ : Matrix Wd Wd ℂ →ₗ[ℂ] Matrix (I → κ × κ × κ) (I → κ × κ × κ) ℂ}
    (h₃ : FeedRule (J := J) (doubleDecision C) s K₃) :
    Carries s (K₁ ∘ₗ K₂ ∘ₗ K₃) V V := by
  intro ι _ B hB x hx
  rw [← coupled_same hV hB hφ h1 hx]
  refine sum_congr rfl fun a _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  have key : K₂ (K₃ (Matrix.piKronecker x)) * besideFresh (B a) (φ b) =
      K₂ (Matrix.piKronecker fun i => x i ⊗ₖ (1 : Matrix (κ × κ) (κ × κ) ℂ)) *
        besideFresh (B a) (φ b) := by
    rw [h₂, h₂, Matrix.sum_mul, Matrix.sum_mul]
    refine sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_assoc]
    congr 1
    refine h₃ x hx _ fun u j h => near_idle hd hs ?_
    rw [Matrix.mul_apply] at h
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
    have hu := hG c u v (left_ne_zero_of_mul hv)
    have hv := right_ne_zero_of_mul hv
    obtain ⟨c, hc, ha⟩ := same_near hV hB (left_ne_zero_of_mul hv)
    refine ((hφ b).1 _ (right_ne_zero_of_mul hv)).imp ?_ ?_ <;>
    · rintro ⟨c', hc', ha'⟩
      refine ⟨c + c', C.add_mem hc hc', fun i hi => ?_⟩
      have h := ha i hi
      have h' := ha' i hi
      simp only at h h'
      rw [Pi.add_apply, h, h']
      first
      | exact (congrArg (fun z => z.2.1) (hu i hi)).symm
      | exact (congrArg (fun z => z.2.2) (hu i hi)).symm
  have := h₂' (fun i => x i ⊗ₖ (1 : Matrix (κ × κ) (κ × κ) ℂ)) fun i hi => by
    rw [hx i hi, Matrix.one_kronecker_one]
  rw [this] at key
  have hb : (B a)ᴴ * (beside (φ b))ᴴ = (besideFresh (B a) (φ b))ᴴ := by
    rw [← Matrix.conjTranspose_mul, beside_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc _ (beside (φ b)), beside_apply,
    Matrix.mul_assoc, key, Matrix.mul_assoc]

/-- A correction with two syndromes keeps the words supported in the code, up to damage at one
site. -/
theorem pass_keeps (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Wd))
    {P : Program G₁ ∅ₚ ((duo p).many I)} (hP : FairSource C P) {V : Matrix Wd J ℂ}
    (hV : SupportedRows C V) : Keeps (doublePass C P) V V := by
  have hc : ∀ s : Finset I, s.card ≤ 1 → Carries s (doublePass C P).pull V V := by
    intro s hs
    obtain ⟨β, _, φ, hφ, h1, h₁⟩ := attach_pull P
    obtain ⟨γ, _, G, hG, h₂, h₂'⟩ := couple_pull (p := p) s
    have := pass_carries hd hs hV (fun b => hP.pad.clean _ (hφ b) s) h1 hG h₁ h₂
      (fun y _ => h₂' y) (feed_pull_rule (doubleDecision C) (cell p) (duo p) s)
    refine (congrArg (Carries s · V V) (LinearMap.ext fun R => ?_)).mp this
    rw [doublePass, interact, Program.pull_seq, Program.pull_seq]
    rfl
  refine ⟨hc, fun K hK => ?_⟩
  rcases hK.seq with ⟨F, hF, hr⟩ | ⟨F, hF, hr⟩
  · rcases hF.seq with ⟨F, hF, hr'⟩ | ⟨F, hF, hr'⟩
    · rcases attach_hit P hF with ⟨E, hE, hr''⟩ | ⟨S, hS, β, _, φ, hφ, h1, h₁⟩
      · obtain ⟨-, h⟩ := local_sites (Program.Batch.assemble_local
          (fun _ : I => extraWait (hold (cell p)) P.time) fun _ => by
            rw [wait_time, hold_time, Nat.add_comm]) (F := fun _ => 1) (by simp)
              (fun _ => (wait_exact _ (hold_exact (cell p)) P.time).line)
        obtain ⟨j, hj⟩ := h E hE
        obtain ⟨-, -, β, _, O, -, hO, -⟩ := hE.ops
        have h₀ := carries_sites (s := {j}) (F := fun _ => 1) (by simp)
          (fun x hx => hj x (hx j (mem_singleton_self j))) V
        rw [Matrix.piKronecker_one, Matrix.one_mul] at h₀
        refine ⟨{j}, (card_singleton j).le, ?_⟩
        refine (congrArg (Carries {j} · V V) (LinearMap.ext fun R => ?_)).mp
          (h₀.comp hO (hc {j} (card_singleton j).le))
        rw [hr, hr', hr'', doublePass, interact, LinearMap.comp_apply, Program.pull_seq,
          Program.pull_seq]
      obtain ⟨s, hs, hf⟩ := hP.pad.fault S hS
      obtain ⟨γ, _, G, hG, h₂, h₂'⟩ := couple_pull (p := p) s
      refine ⟨s, hs, ?_⟩
      have := pass_carries hd hs hV (fun b => hf _ (hφ b)) h1 hG h₁ h₂
        (fun y _ => h₂' y) (feed_pull_rule (doubleDecision C) (cell p) (duo p) s)
      refine (congrArg (Carries s · V V) (LinearMap.ext fun R => ?_)).mp this
      rw [hr, hr']
      rfl
    obtain ⟨j, γ, _, G, hG, h₂, h₂'⟩ := couple_hit hF
    obtain ⟨β, _, φ, hφ, h1, h₁⟩ := attach_pull P
    refine ⟨{j}, (card_singleton j).le, ?_⟩
    have := pass_carries hd (card_singleton j).le hV (fun b => hP.pad.clean _ (hφ b) _) h1 hG h₁ h₂
      (fun y hy => h₂' y (hy j (mem_singleton_self j)))
        (feed_pull_rule (doubleDecision C) (cell p) (duo p) {j})
    refine (congrArg (Carries {j} · V V) (LinearMap.ext fun R => ?_)).mp this
    rw [hr, hr']
    rfl
  obtain ⟨j, h₃⟩ := feed_hit_rule (J := J) (doubleDecision C) (cell p) (duo p) hF
  obtain ⟨β, _, φ, hφ, h1, h₁⟩ := attach_pull P
  obtain ⟨γ, _, G, hG, h₂, h₂'⟩ := couple_pull (p := p) {j}
  refine ⟨{j}, (card_singleton j).le, ?_⟩
  have := pass_carries hd (card_singleton j).le hV (fun b => hP.pad.clean _ (hφ b) _) h1 hG h₁ h₂
    (fun y _ => h₂' y) h₃
  refine (congrArg (Carries {j} · V V) (LinearMap.ext fun R => ?_)).mp this
  rw [hr, Program.pull_seq]
  rfl

omit [Nonempty I] in
/-- Two copies of a source of uniform words. -/
theorem fair_pair {P : Program G₁ ∅ₚ Letters} (hc : P.Line (uniformColumn C))
    (hs : ∀ S, P.Spot S → ∃ s : Finset I, s.card ≤ 1 ∧ ∀ φ ∈ S, ∀ c ∈ C, (∀ i ∈ s, c i = 0) →
      ∀ x u, φ (x + c) u = φ x u) : FairSource C (pairSource P P rfl) := by
  have hn {V} (hV : P.act 0 V) (s : Finset I) {y : Wd} (h : V y () ≠ 0) : NearCode C s y := by
    obtain ⟨c, rfl⟩ := hc V hV
    refine ⟨y, ?_, fun _ _ => rfl⟩
    by_contra hy
    exact h (by rw [Matrix.smul_apply, uniform_supported C y hy, smul_zero])
  have hi {V} (hV : P.act 0 V) {d : Wd} (hd : d ∈ C) (y : Wd) : V (y + d) () = V y () := by
    obtain ⟨c, rfl⟩ := hc V hV
    rw [Matrix.smul_apply, Matrix.smul_apply]
    congr 1
    have h : y + d ∈ C.toAddSubgroup ↔ y ∈ C.toAddSubgroup := C.add_mem_iff_left hd
    rw [uniformColumn, Matrix.of_apply, Matrix.of_apply, syndromeTarget, syndromeTarget]
    by_cases hy : y ∈ C.toAddSubgroup
    · rw [ite_eq_left (h.mpr hy), ite_eq_left hy]
    rw [ite_eq_right fun h' => hy (h.mp h'), ite_eq_right hy]
  constructor
  · intro φ hφ s
    obtain ⟨a, b, V₁, V₂, hab, h₁, h₂, rfl⟩ := pair_act hφ
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
    exact ⟨fun y hy => .inl (hn h₁ s (left_ne_zero_of_mul hy)),
      fun d hd _ y => congrArg₂ (· * ·) (hi h₁ hd _) (hi h₂ hd _)⟩
  intro S hS
  obtain ⟨S₁, hS₁, hr⟩ := hS.route
  rcases hS₁.par with ⟨S₂, hS₂, h⟩ | ⟨S₂, hS₂, h⟩ <;> obtain ⟨s, hs, hj⟩ := hs S₂ hS₂ <;>
    refine ⟨s, hs, fun φ hφ => ?_⟩ <;> obtain ⟨A, hA, rfl⟩ := hr φ hφ
  · obtain ⟨V₁, h₁, V₂, h₂, rfl⟩ := h A hA
    exact ⟨fun y hy => .inr (hn h₂ s (right_ne_zero_of_mul hy)),
      fun d hd hz y => congrArg₂ (· * ·) (hj V₁ h₁ d hd hz _ ()) (hi h₂ hd _)⟩
  obtain ⟨V₂, h₂, V₁, h₁, rfl⟩ := h A hA
  exact ⟨fun y hy => .inl (hn h₁ s (left_ne_zero_of_mul hy)),
    fun d hd hz y => congrArg₂ (· * ·) (hi h₁ hd _) (hj V₂ h₂ d hd hz _ ())⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open Network ReversibleArithmetic PolynomialMachine

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (f : PolynomialFrame I p)

/-- The recovery keeps the encoding: for every place of one faulty gate there is one site such that
the expectation values of the observables trivial on this site are those of the code word. -/
theorem refresh_keeps (hd : 2 ≤ f.degree) : Keeps f.refresh f.encodeWord f.encodeWord := by
  obtain ⟨hl, hh⟩ := NativeFlaggedSUM.FeedbackPlan.polynomial_twoSUM_distances f.points f.inj
    f.degree f.length
  have h₁ := pass_keeps (by rw [hl]; exact_mod_cast (by omega : 3 ≤ 2 * f.degree + 1))
    (fair_pair (f.lowSource_clean hd) fun S hS => f.lowSource_spot hd hS)
    fun x hx a => by_contra fun h => hx (f.dit_support (a, x) h)
  have h₂ := pass_keeps (by rw [hh]; exact_mod_cast (by omega : 3 ≤ f.degree + 1))
    (fair_pair (f.highSource_clean hd) fun S hS => f.highSource_spot hd hS) f.supported_phase
  have h₃ := spin_keeps (fun i => -f.weights i) ((weightedFourierCircuit p f.weights).op *
    f.encodeWord)
  rw [negative_weight, ← Matrix.mul_assoc, show (weightedFourierCircuit p f.weights).opᴴ *
    (weightedFourierCircuit p f.weights).op = 1 from Matrix.mem_unitaryGroup_iff'.mp
      (weightedFourierCircuit p f.weights).op_mem_unitaryGroup, Matrix.one_mul] at h₃
  exact ((h₁.seq (spin_keeps f.weights _)).seq h₂).seq h₃

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
