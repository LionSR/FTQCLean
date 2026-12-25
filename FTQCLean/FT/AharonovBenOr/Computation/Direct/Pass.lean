/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Expectation
import FTQCLean.FT.AharonovBenOr.Computation.Direct.Sources

/-!
# One fault in a correction with two syndromes

Let `C` be a code of distance at least three and let the words of the source be invariant under the
translations of both halves by the words of `C` that vanish at the damaged site. A correction with
two syndromes then keeps every word supported in `C` up to damage at one site, which depends only on
the place of the fault.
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

variable {C : LinearCode (ZMod p) I} {s : Finset I}

/-- A word that agrees with a code word outside `s`. -/
def NearCode (C : LinearCode κ I) (s : Finset I) (y : Wd) : Prop := ∃ c ∈ C, Agrees s c y

omit [DecidableEq I] in
/-- If one of the two syndromes is that of an error in `s`, nothing is corrected outside `s`. -/
theorem near_idle (hd : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set Wd)) (hs : s.card ≤ 1)
    {r : I → κ × κ} (h : NearCode C s (fun i => (r i).1) ∨ NearCode C s fun i => (r i).2) :
    Idle (doubleDecision C) s r := by
  classical
  intro w hw i hi
  rw [doubleDecision]
  split
  · rename_i hc
    obtain ⟨c, hC, ha⟩ : NearCode C s fun i => (w i).1 := by
      rcases h with ⟨c, hC, h⟩ | ⟨c, hC, h⟩
      · refine ⟨c, hC, fun k hk => ?_⟩
        exact (h k hk).trans (by simp only [hw k hk])
      refine ⟨c + ((fun j => (w j).1) - fun j => (w j).2), C.add_mem hC hc, fun k hk => ?_⟩
      have : c k = (w k).2 := (h k hk).trans (by simp only [hw k hk])
      simp [this]
    have he : correctionLeader C (fun j => (w j).1) = (fun j => (w j).1) - c := by
      refine correctionLeader_eq_error C _ _ (by simpa using hC) (le_trans ?_ hd)
      have : hammingNorm ((fun j => (w j).1) - c) ≤ s.card := by
        refine card_le_card fun k hk => ?_
        by_contra hn
        exact (mem_filter.mp hk).2 (by simp [ha k hn])
      exact_mod_cast (by omega : 2 * hammingNorm ((fun j => (w j).1) - c) + 1 ≤ 3)
    have : c i = (w i).1 := ha i hi
    rw [he, Pi.sub_apply, this, sub_self, neg_zero]
    exact Equiv.addRight_zero
  rfl

/-- The words of a source that are good up to damage in `s`. -/
def Fair (C : LinearCode κ I) (s : Finset I) (φ : Matrix (I → κ × κ) Unit ℂ) : Prop :=
  (∀ y, φ y () ≠ 0 → NearCode C s (fun i => (y i).1) ∨ NearCode C s fun i => (y i).2) ∧
    ∀ d ∈ C, (∀ i ∈ s, d i = 0) → ∀ y, φ (fun i => ((y i).1 + d i, (y i).2 + d i)) () = φ y ()

/-! ### The observables after the coupling -/

/-- The part of an observable that changes a letter by `d`. -/
def shiftPart (d : κ) (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun a b => if a - b = d then M a b else 0

/-- The translation of both letters of a pair. -/
def bothShift (d : κ) : Matrix (κ × κ) (κ × κ) ℂ :=
  Matrix.of fun y z => if z = (y.1 + d, y.2 + d) then 1 else 0

theorem shift_sum (M : Matrix κ κ ℂ) : ∑ d, shiftPart d M = M := by
  ext a b
  simp [Matrix.sum_apply, shiftPart]

theorem coupled_sum (M : Matrix κ κ ℂ) :
    (forwardMatrix (sumTwo p))ᴴ * (M ⊗ₖ (1 : Matrix (κ × κ) (κ × κ) ℂ)) *
      forwardMatrix (sumTwo p) = ∑ d, shiftPart d M ⊗ₖ bothShift d := by
  ext ⟨a, y⟩ ⟨b, z⟩
  rw [post_perm, Matrix.sum_apply, Finset.sum_eq_single (a - b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (sumTwo p (a, y))]
    · have h : ((a + y.1, a + y.2) = (b + z.1, b + z.2)) ↔ z = (y.1 + (a - b), y.2 + (a - b)) := by
        rw [Prod.ext_iff, Prod.ext_iff]
        refine and_congr ?_ ?_ <;> constructor <;> intro h
        · exact (eq_sub_of_add_eq' h.symm).trans (by ring)
        · exact (by rw [show z.1 = _ from h]; ring)
        · exact (eq_sub_of_add_eq' h.symm).trans (by ring)
        · exact (by rw [show z.2 = _ from h]; ring)
      rw [Matrix.conjTranspose_apply, fwd, ite_eq_left rfl, star_one, one_mul,
        Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      change M a b * (if (a + y.1, a + y.2) = (b + z.1, b + z.2) then (1 : ℂ) else 0) =
        (if a - b = a - b then M a b else 0) *
          if z = (y.1 + (a - b), y.2 + (a - b)) then (1 : ℂ) else 0
      rw [ite_eq_left rfl]
      simp only [h]
    · intro c _ hc
      rw [Matrix.conjTranspose_apply, fwd, ite_eq_right hc, star_zero, zero_mul]
    simp
  · intro d _ hd
    rw [Matrix.kroneckerMap_apply, shiftPart, Matrix.of_apply, ite_eq_right (Ne.symm hd), zero_mul]
  simp

omit [DecidableEq I] in
theorem beside_inner {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq I]
    (A A' : Matrix (I → X) J ℂ) (φ φ' : Matrix (I → Y) Unit ℂ) :
    (besideFresh A φ)ᴴ * besideFresh A' φ' = (φᴴ * φ') () () • (Aᴴ * A') := by
  ext j k
  have h : ((besideFresh A φ)ᴴ * besideFresh A' φ') j k = ∑ y : I → Y, ∑ x : I → X,
      star (A x j * φ y ()) * (A' x k * φ' y ()) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (combineEquiv I X Y), Fintype.sum_prod_type]
    rfl
  rw [h, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, star_mul']
  ring

omit [DecidableEq I] in
theorem shift_apply [DecidableEq I] (d : Wd) (φ : Matrix (I → κ × κ) Unit ℂ) (y : I → κ × κ) :
    (Matrix.piKronecker (fun i => bothShift (d i)) * φ) y () =
      φ (fun i => ((y i).1 + d i, (y i).2 + d i)) () := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun i => ((y i).1 + d i, (y i).2 + d i)]
  · rw [Matrix.piKronecker_apply, prod_eq_one, one_mul]
    intro i _
    exact ite_eq_left rfl
  · intro z _ hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    rw [Matrix.piKronecker_apply, prod_eq_zero (mem_univ i), zero_mul]
    exact ite_eq_right hi
  simp

omit [DecidableEq I] in
theorem beside_mul {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq I]
    (E : I → Matrix X X ℂ) (F : I → Matrix Y Y ℂ) (A : Matrix (I → X) J ℂ)
    (φ : Matrix (I → Y) Unit ℂ) : Matrix.piKronecker (fun i => E i ⊗ₖ F i) * besideFresh A φ =
      besideFresh (Matrix.piKronecker E * A) (Matrix.piKronecker F * φ) :=
  (zip_apply E F A _).symm

/-- The coupling with a good source has no effect on the expectation values off `s`. -/
theorem coupled_same {ι β : Type} [Fintype ι] [Fintype β] {V : Matrix Wd J ℂ}
    (hV : SupportedRows C V) {B : ι → Matrix Wd J ℂ} (hB : Same s B V)
    {φ : β → Matrix (I → κ × κ) Unit ℂ} (hφ : ∀ b, Fair C s (φ b)) (h1 : ∑ b, (φ b)ᴴ * φ b = 1)
    {x : I → Matrix κ κ ℂ} (hx : ∀ i ∈ s, x i = 1) :
    ∑ a, ∑ b, (besideFresh (B a) (φ b))ᴴ * (Matrix.piKronecker fun i =>
      (forwardMatrix (sumTwo p))ᴴ * (x i ⊗ₖ (1 : Matrix (κ × κ) (κ × κ) ℂ)) *
        forwardMatrix (sumTwo p)) * besideFresh (B a) (φ b) = Vᴴ * Matrix.piKronecker x * V := by
  let g (d : Wd) : ℂ := ∑ b, ((φ b)ᴴ * (Matrix.piKronecker (fun i => bothShift (d i)) * φ b)) () ()
  let m (d : Wd) : Matrix Wd Wd ℂ := Matrix.piKronecker fun i => shiftPart (d i) (x i)
  have hsum : ∑ d, m d = Matrix.piKronecker x := by
    rw [tensor_total fun i d => shiftPart d (x i)]
    simp only [shift_sum]
  have hT (T : Matrix Wd J ℂ) : ∑ b, (besideFresh T (φ b))ᴴ * (Matrix.piKronecker fun i =>
      (forwardMatrix (sumTwo p))ᴴ * (x i ⊗ₖ (1 : Matrix (κ × κ) (κ × κ) ℂ)) *
        forwardMatrix (sumTwo p)) * besideFresh T (φ b) = ∑ d, g d • (Tᴴ * m d * T) := by
    simp only [coupled_sum]
    rw [← tensor_total fun i d => shiftPart d (x i) ⊗ₖ bothShift d]
    simp only [Matrix.mul_sum, Matrix.sum_mul, g, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_assoc, beside_mul, beside_inner, Matrix.mul_assoc]
  simp only [hT]
  rw [Finset.sum_comm, ← hsum, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [← Finset.smul_sum]
  by_cases hds : ∀ i ∈ s, d i = 0
  · rw [hB (fun i => shiftPart (d i) (x i)) fun i hi => ?_]
    · by_cases hdC : d ∈ C
      · have : g d = 1 := by
          have h : ∀ b, Matrix.piKronecker (fun i => bothShift (d i)) * φ b = φ b := by
            intro b
            ext y ⟨⟩
            rw [shift_apply, (hφ b).2 d hdC hds]
          simp only [g, h]
          rw [← Matrix.sum_apply, h1, Matrix.one_apply_eq]
        rw [this, one_smul]
      have : Vᴴ * m d * V = 0 := by
        ext j k
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine sum_eq_zero fun v _ => ?_
        by_cases hv : v ∈ C
        · rw [Matrix.mul_apply, Finset.sum_mul]
          refine sum_eq_zero fun u _ => ?_
          by_cases hu : u ∈ C
          · obtain ⟨i, hi⟩ : ∃ i, u i - v i ≠ d i := by
              by_contra! hn
              exact hdC (by rw [← funext hn]; exact C.sub_mem hu hv)
            rw [show m d u v = 0 from ?_, mul_zero, zero_mul]
            refine (Matrix.piKronecker_apply _ _ _).trans (prod_eq_zero (mem_univ i) ?_)
            exact ite_eq_right hi
          rw [Matrix.conjTranspose_apply, hV u hu, star_zero, zero_mul, zero_mul]
        rw [hV v hv, mul_zero]
      rw [this, smul_zero]
    rw [hds i hi, hx i hi]
    ext a b
    simp [shiftPart, Matrix.one_apply, sub_eq_zero]
  push Not at hds
  obtain ⟨i, hi, hne⟩ := hds
  have : m d = 0 := by
    ext u v
    refine (Matrix.piKronecker_apply _ _ _).trans (prod_eq_zero (mem_univ i) ?_)
    rw [hx i hi, shiftPart, Matrix.of_apply, Matrix.one_apply]
    split
    · rw [ite_eq_right]
      rename_i h
      intro h'
      exact hne (by rw [← h, h', sub_self])
    rfl
  simp [this]

/-- Words equal to a code word off `s` are supported near the code. -/
theorem same_near {ι : Type} [Fintype ι] {V : Matrix Wd J ℂ} (hV : SupportedRows C V)
    {B : ι → Matrix Wd J ℂ} (hB : Same s B V) {a : ι} {y : Wd} {j : J} (h : B a y j ≠ 0) :
    NearCode C s y := by
  classical
  by_contra hn
  let x : I → Matrix κ κ ℂ := fun i => if i ∈ s then 1 else Matrix.single (y i) (y i) 1
  have hx (u v : Wd) : Matrix.piKronecker x u v = if u = v ∧ Agrees s u y then 1 else 0 := by
    rw [Matrix.piKronecker_apply]
    split
    · rename_i h
      refine prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [x, ite_eq_left hi, h.1, Matrix.one_apply_eq]
      simp only [x, ite_eq_right hi, ← h.1, h.2 i hi, Matrix.single_apply_same]
    rename_i h
    by_cases huv : u = v
    · have : ∃ i ∉ s, u i ≠ y i := by
        by_contra! hc
        exact h ⟨huv, hc⟩
      obtain ⟨i, hi, hne⟩ := this
      refine prod_eq_zero (mem_univ i) ?_
      simp only [x, ite_eq_right hi, Matrix.single_apply]
      exact ite_eq_right fun h => hne h.1.symm
    obtain ⟨i, hne⟩ := Function.ne_iff.mp huv
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hi : i ∈ s
    · simp only [x, ite_eq_left hi, Matrix.one_apply_ne hne]
    simp only [x, ite_eq_right hi, Matrix.single_apply]
    exact ite_eq_right fun h => hne (h.1.symm.trans h.2)
  have key (T : Matrix Wd J ℂ) : (Tᴴ * Matrix.piKronecker x * T) j j =
      ∑ u, if Agrees s u y then ((‖T u j‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · rw [hx, Matrix.conjTranspose_apply]
      by_cases hv : Agrees s v y
      · rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_left hv, mul_one, Complex.star_def, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [ite_eq_right fun h => hv h.2, ite_eq_right hv, mul_zero, zero_mul]
    · intro u _ hu
      rw [hx, ite_eq_right fun h => hu h.1, mul_zero]
    simp
  have h0 := congrFun (congrFun (hB x fun i hi => ite_eq_left hi) j) j
  rw [key, Matrix.sum_apply] at h0
  simp only [key] at h0
  rw [Finset.sum_eq_zero (s := univ) (f := fun u => if Agrees s u y then
    ((‖V u j‖ ^ 2 : ℝ) : ℂ) else 0)] at h0
  · have h2 : ∑ a, ∑ u, (if Agrees s u y then ‖B a u j‖ ^ 2 else 0 : ℝ) = 0 := by
      rw [← Complex.ofReal_eq_zero]
      push_cast
      rw [← h0]
      refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
      split <;> simp
    have hp : ∀ a u, (0 : ℝ) ≤ if Agrees s u y then ‖B a u j‖ ^ 2 else 0 := by
      intro a u
      split <;> positivity
    have h3 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun u _ => hp a u).mp h2 a
      (mem_univ a)
    have h4 := (sum_eq_zero_iff_of_nonneg fun u _ => hp a u).mp h3 y (mem_univ y)
    rw [ite_eq_left (show Agrees s y y from fun _ _ => rfl)] at h4
    exact h (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  intro u _
  split
  · rename_i hu
    rw [hV u fun hc => hn ⟨u, hc, hu⟩]
    simp
  rfl

end

end FTQCLean.AharonovBenOr.PolynomialMachine
