/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.AlphabetMajority
import FTQCLean.FT.AharonovBenOr.PairedFaultyReadout

/-!
# Recursive polynomial decoding of measured reports

This is direct classical decoding, not majority on raw polynomial
evaluations or a circuit for Aharonov--Ben-Or's redundant quantum
decoder. It reuses the established tree and sparse-mask predicates.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

namespace Word

variable {A : Type} {m : ℕ}

/-- An ideal report tree has a valid outer row of logical child
symbols, with each child separately encoded by the same row rule. -/
def RowEncoded (C : A → (Fin m → A) → Prop) : {r : ℕ} → A → Word A m r → Prop
  | 0, a, x => x = a
  | _ + 1, a, x => ∃ row, C a row ∧ ∀ i, RowEncoded C (row i) (x i)

/-- Apply a total row decoder bottom-up. No fault mask is passed to the
decoder; it appears only in the proof of correctness. -/
def decodeRows (D : (Fin m → A) → A) : {r : ℕ} → Word A m r → A
  | 0, x => x
  | _ + 1, x => D (fun i => decodeRows D (x i))

variable [DecidableEq A]

/-- At each level only the number of failed children matters. No
assumption is made on the outputs of the failed children. -/
theorem decodeRows_of_sparse (C : A → (Fin m → A) → Prop)
    (D : (Fin m → A) → A) {k : ℕ}
    (hD : ∀ a row y, C a row → tally (fun i => decide (y i ≠ row i)) ≤ k → D y = a)
    {r : ℕ} {a : A} {x y : Word A m r}
    (hx : RowEncoded C a x) (hy : Labels.Sparse k (differs y x)) :
    decodeRows D y = a := by
  induction r generalizing a with
  | zero =>
    change A at x y
    have h : decide ((show A from y) ≠ (show A from x)) = false := hy
    have hxy : y = x := by simpa using h
    exact hxy.trans hx
  | succ r ih =>
    obtain ⟨row, hrow, hchild⟩ := hx
    let bad : Fin m → Bool := fun i => Labels.bad k (differs (y i) (x i))
    let out : Fin m → A := fun i => decodeRows D (y i)
    have hcnt : tally bad ≤ k := (Labels.sparse_succ _).mp hy
    change D out = a
    apply hD a row out hrow
    refine (tally_mono (g := bad) ?_).trans hcnt
    intro i hi
    cases hb : bad i
    · have hcorrect : out i = row i := ih (hchild i) hb
      simp [hcorrect] at hi
    · rfl

/-- An explicitly supplied sparse superset of the disagreements is
also sufficient, including masks that contain unchanged leaves. -/
theorem decodeRows_of_retained_eq (C : A → (Fin m → A) → Prop)
    (D : (Fin m → A) → A) {k : ℕ}
    (hD : ∀ a row y, C a row → tally (fun i => decide (y i ≠ row i)) ≤ k → D y = a)
    {r : ℕ} {a : A} {x y : Word A m r} {mask : Labels m r}
    (filler : A) (hx : RowEncoded C a x) (hm : Labels.Sparse k mask)
    (hview : retain filler mask y = retain filler mask x) :
    decodeRows D y = a := by
  apply decodeRows_of_sparse C D hD hx
  have hc := (retain_eq_iff filler mask y x).mp hview
  cases h : Labels.bad k (differs y x)
  · exact h
  · have hh := hc.bad_mono h
    rw [show Labels.bad k mask = false from hm] at hh
    contradiction

end Word

open TwoBlockSumBoundary RecoveryFaultSets

/-- Connect the executable tree tally to the finite row support
cardinality consumed by the polynomial decoder. -/
theorem tally_eq_filter_card {m : ℕ} (f : Fin m → Bool) :
    tally f = (univ.filter fun i => f i = true).card := by
  have ht (n : ℕ) (g : Fin n → Bool) :
      tally g = ∑ i, if g i then (1 : ℕ) else 0 := by
    induction n with
    | zero => simp [tally]
    | succ n ih => rw [tally, Fin.sum_univ_castSucc, ih]
  simpa only [Finset.sum_boole, Nat.cast_id] using ht m f

variable {m p : ℕ} [Fact p.Prime]

/-- An ideal row is in the support of the normalized one-level
polynomial ket. This keeps the classical readout radius separate
from the quantum code's correction radius. -/
theorem polynomialRow_of_tally (α : Fin m → ZMod p) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {d k : ℕ} (hd : d < m) (hk : 2 * k ≤ m - (d + 1))
    (a : ZMod p) (x y : Fin m → ZMod p)
    (hx : polynomialLabelKet α hα d a x ≠ 0)
    (hy : tally (fun i => decide (y i ≠ x i)) ≤ k) :
    polynomialReadLabel α d y = a := by
  let e := y - x
  have he : (wordSupport e).card ≤ k := by
    rw [tally_eq_filter_card] at hy
    simpa [e, wordSupport, sub_eq_zero] using hy
  have hcard : 2 * (wordSupport e).card ≤ Fintype.card (Fin m) - (d + 1) := by
    simpa only [Fintype.card_fin] using (Nat.mul_le_mul_left 2 he).trans hk
  have hd' : d < Fintype.card (Fin m) := by simpa using hd
  have hr := readoutDistance_of_support α hi hd' (e := e) (Subset.rfl) hcard
  have hxy : x + e = y := by dsimp [e]; abel
  simpa only [hxy] using polynomialReadLabel_of_error α hi hα hd' hx hr

/-- Exact recursive Reed--Solomon decoding of a hierarchically sparse
measured report. The physical noise model must supply this sparsity. -/
theorem recursivePolynomialReadout_of_sparse
    (α : Fin m → ZMod p) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d k r : ℕ} (hd : d < m) (hk : 2 * k ≤ m - (d + 1))
    {a : ZMod p} {x y : Word (ZMod p) m r}
    (hx : Word.RowEncoded (fun b row => polynomialLabelKet α hα d b row ≠ 0) a x)
    (hy : Labels.Sparse k (Word.differs y x)) :
    Word.decodeRows (polynomialReadLabel α d) y = a :=
  Word.decodeRows_of_sparse _ _ (polynomialRow_of_tally α hi hα hd hk) hx hy

section Instrument

variable {A O R : Type} [Fintype A] [Fintype O]

/-- The measured alphabet can include hidden work and native history;
only its reported word is used to classify an outcome. -/
noncomputable def decodedReportBlock (tag : O → A) [DecidableEq A] (V : Matrix O A ℂ)
    (ψ : R × A → ℂ) (a : A) : Matrix R R ℂ :=
  fun r r' => ∑ o with tag o = a,
    (V *ᵥ fun b => ψ (r, b)) o * star ((V *ᵥ fun b => ψ (r', b)) o)

/-- Coherent amplitudes supported in the correct bucket give the exact
unnormalized conditional reference matrix. The completeness hypothesis
is on the physical dilation, not on any selected good outcome. -/
theorem decodedReportBlock_eq_ideal [DecidableEq A]
    (tag : O → A) (V : Matrix O A ℂ) (hv : Vᴴ * V = 1)
    (hs : ∀ o b, b ≠ tag o → V o b = 0)
    (ψ : R × A → ℂ) (a : A) :
    decodedReportBlock tag V ψ a = idealOutput (fun r => ψ (r, a)) := by
  classical
  have hn : (∑ o, V o a * star (V o a)) = 1 := by
    have h := congrArg (fun M : Matrix A A ℂ => M a a) hv
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      mul_comm] using h
  have hmass : (∑ o with tag o = a, V o a * star (V o a)) = 1 := by
    rw [← hn, sum_filter]
    apply sum_congr rfl
    intro o _
    by_cases h : tag o = a
    · simp [h]
    · simp [h, hs o a (Ne.symm h)]
  have he (r : R) (o : O) (ho : tag o = a) :
      (V *ᵥ fun b => ψ (r, b)) o = V o a * ψ (r, a) := by
    rw [Matrix.mulVec, dotProduct, sum_eq_single a]
    · intro b _ hb
      rw [hs o b (ho.symm ▸ hb), zero_mul]
    · simp
  ext r r'
  change _ = ψ (r, a) * star (ψ (r', a))
  rw [← one_mul (ψ (r, a) * star (ψ (r', a))), ← hmass, sum_mul]
  apply sum_congr rfl
  intro o ho
  have htag := (mem_filter.mp ho).2
  rw [he r o htag, he r' o htag, star_mul]
  ring

end Instrument

/-- Sufficient all-label support condition for an exact terminal
instrument. Different populated outcomes may use different allowed
sparse masks, and no independence of the reports is required. -/
theorem recursivePolynomialReadout_eq_ideal {O R : Type} [Fintype O]
    (α : Fin m → ZMod p) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d k r : ℕ} (hd : d < m) (hk : 2 * k ≤ m - (d + 1))
    (report : O → Word (ZMod p) m r) (V : Matrix O (ZMod p) ℂ) (hv : Vᴴ * V = 1)
    (hs : ∀ o a, V o a ≠ 0 → ∃ x,
      Word.RowEncoded (fun b row => polynomialLabelKet α hα d b row ≠ 0) a x ∧
        Labels.Sparse k (Word.differs (report o) x))
    (ψ : R × ZMod p → ℂ) (a : ZMod p) :
    decodedReportBlock (fun o => Word.decodeRows (polynomialReadLabel α d) (report o))
      V ψ a = idealOutput (fun x => ψ (x, a)) := by
  apply decodedReportBlock_eq_ideal _ V hv _ ψ a
  intro o b hb
  by_contra hn
  obtain ⟨x, hx, hr⟩ := hs o b hn
  exact hb (recursivePolynomialReadout_of_sparse α hi hα hd hk hx hr).symm

end FTQCLean.AharonovBenOr
