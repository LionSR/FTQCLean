/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMRecordedTape

/-!
# Signed differences of complete raw tape columns

These bounds telescope the actual physical instruments, keeping all labels.
Feedback may depend on the first tape, but both instruments use the same
label space and no outcome is resampled or normalized.
-/

open Matrix Finset
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM

open HermitianRecordChronology KrausRecordTraceNorm RecordChronology
open NativeFlaggedPattern TwoBlockSumBoundary AddressedFaultSupport

noncomputable section

section Columns

variable {m : ℕ} {O J : Type*} [Fintype O] [Fintype J]


/-- Two consecutive full records admit a signed telescoping bound on
arbitrary Hermitian input. The tail may be selected by the first label. -/
theorem bind_column_sub_le
    (A B : O → Hermitian m →ₗ[ℝ] Hermitian m)
    (C D : O → J → Hermitian m →ₗ[ℝ] Hermitian m) (a b : ℝ)
    (hb : 0 ≤ b)
    (hB : ∀ X, (∑ o, (traceGauge m).size (B o X)) ≤ (traceGauge m).size X)
    (hC : ∀ o X, (∑ j, (traceGauge m).size (C o j X)) ≤ (traceGauge m).size X)
    (hAB : ∀ X, (∑ o, (traceGauge m).size (A o X - B o X)) ≤ a * (traceGauge m).size X)
    (hCD : ∀ o X, (∑ j, (traceGauge m).size (C o j X - D o j X)) ≤ b * (traceGauge m).size X)
    (X : Hermitian m) :
    (∑ o, ∑ j, (traceGauge m).size (C o j (A o X) - D o j (B o X))) ≤
      (a + b) * (traceGauge m).size X := by
  calc
    _ ≤ ∑ o, ((traceGauge m).size (A o X - B o X) + b * (traceGauge m).size (B o X)) := by
      apply sum_le_sum
      intro o _
      calc
        _ ≤ ∑ j, ((traceGauge m).size (C o j (A o X - B o X)) +
            (traceGauge m).size (C o j (B o X) - D o j (B o X))) := by
          apply sum_le_sum
          intro j _
          rw [show C o j (A o X) - D o j (B o X) =
            C o j (A o X - B o X) + (C o j (B o X) - D o j (B o X)) by
              rw [map_sub]
              abel]
          exact (traceGauge m).add_le _ _
        _ ≤ _ := by
          rw [sum_add_distrib]
          exact add_le_add (hC o _) (hCD o _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, add_mul]
      exact add_le_add (hAB X) (mul_le_mul_of_nonneg_left (hB X) hb)

end Columns

section Tape

variable {m n : ℕ} {T : Fin n → Type}

/-- A column on the entire tape acts linearly on the incoming block. -/
def tapeColumn (A : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (u : (i : Fin n) → T i) : Hermitian m →ₗ[ℝ] Hermitian m :=
  sandwich (chronologicalKraus A u)

theorem tapeColumn_apply (A : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (u : (i : Fin n) → T i) (X : Hermitian m) :
    tapeColumn A u X = runTape (fun i t => sandwich (A i t)) u X :=
  (runTape_sandwich A u X).symm

variable [∀ i, Fintype (T i)]

theorem tapeColumn_contraction (A : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i, ∑ o, (A i o)ᴴ * A i o = 1) (X : Hermitian m) :
    (∑ u, (traceGauge m).size (tapeColumn A u X)) ≤ (traceGauge m).size X :=
  complete_column_le _ (chronologicalKraus_complete A hA) X

/-- Telescope over heterogeneous raw outcomes in physical order.
This counts gate slots, not samples, and makes no stochastic-independence
assumption about the signed differences. -/
theorem tapeColumn_sub_le
    (A B : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i, ∑ o, (A i o)ᴴ * A i o = 1)
    (hB : ∀ i, ∑ o, (B i o)ᴴ * B i o = 1)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hAB : ∀ i X, (∑ o, (traceGauge m).size (sandwich (A i o) X - sandwich (B i o) X)) ≤
      c i * (traceGauge m).size X)
    (X : Hermitian m) :
    (∑ u, (traceGauge m).size (tapeColumn A u X - tapeColumn B u X)) ≤
      (∑ i, c i) * (traceGauge m).size X := by
  induction n generalizing X with
  | zero =>
      simp [tapeColumn, chronologicalKraus, (traceGauge m).zero]
  | succ n ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv T), Fintype.sum_prod_type, Fin.sum_univ_succ]
      simp only [Fin.consEquiv_apply, tapeColumn, chronologicalKraus, Fin.cons_zero,
        Fin.cons_succ, ← sandwich_mul_same]
      exact bind_column_sub_le (fun o => sandwich (A 0 o)) (fun o => sandwich (B 0 o))
        (fun _ => tapeColumn (fun i : Fin n => A i.succ))
        (fun _ => tapeColumn (fun i : Fin n => B i.succ))
        (c 0) (∑ i : Fin n, c i.succ) (sum_nonneg fun i _ => hc i.succ)
        (complete_column_le (B 0) (hB 0))
        (fun _ => tapeColumn_contraction _ (fun i => hA i.succ))
        (hAB 0) (fun _ Y => ih _ _ (fun i => hA i.succ) (fun i => hB i.succ)
          (fun i => c i.succ) (fun i => hc i.succ) (fun i => hAB i.succ) Y) X

end Tape

section Addressed

open NativeSUMRawAlphabet

variable {S : Type} [Fintype S] [DecidableEq S] {Y : S → Type}
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  {gs : List (Gate Y)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}


theorem raw_family_complete {j : Gate Y} {O : Type} [Fintype O]
    (L : LocalFamily j O) (b : Bool) :
    ∑ o, (L.raw b o)ᴴ * L.raw b o = 1 := by
  cases b with
  | false =>
      have hj : j.opᴴ * j.op = 1 := Matrix.mem_unitaryGroup_iff'.mp j.unitary
      simpa [LocalFamily.raw, Fintype.sum_option] using hj
  | true => exact L.replacement_complete

/-- Transport the exact local signed column estimate from contiguous
system coordinates to the physical configuration type. -/
theorem referenced_raw_budget {j : Gate Y} {O : Type} [Fintype O]
    (L : LocalFamily j O) (b : Bool) (e : Fin m ≃ R × ManyBody.Config Y)
    (X : Hermitian m) :
    (∑ o, (traceGauge m).size (sandwich (referenced e e (L.raw b o)) X -
      sandwich (referenced e e (L.raw false o)) X)) ≤
      (if b then 2 * L.mass else 0) * (traceGauge m).size X := by
  let w := Fintype.equivFin (ManyBody.Config Y)
  let e' := e.trans (Equiv.prodCongr (Equiv.refl R) w)
  have he (A : Matrix (ManyBody.Config Y) (ManyBody.Config Y) ℂ) :
      referenced e' e' (A.submatrix w.symm w.symm) = referenced e e A := by
    ext i j
    simp [referenced_apply, e']
  simpa only [he] using L.raw_budget_at w.symm b e' X

/-- One complete referenced tape, expressed in the common raw alphabet. -/
def rawTapeColumn (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (e : Fin m ≃ R × ManyBody.Config Y) (u : RawHistory K) :
    Hermitian m →ₗ[ℝ] Hermitian m :=
  tapeColumn (fun i t => referenced e e ((L i).raw (b i) t)) u

theorem rawTapeColumn_contracts (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (e : Fin m ≃ R × ManyBody.Config Y) (X : Hermitian m) :
    (∑ u, (traceGauge m).size (rawTapeColumn L b e u X)) ≤ (traceGauge m).size X :=
  tapeColumn_contraction _ (fun i => referenced_complete _ (raw_family_complete (L i) (b i)) e e) X

theorem rawTapeColumn_sub_le (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (e : Fin m ≃ R × ManyBody.Config Y) (X : Hermitian m)
    (c : Fin gs.length → ℝ) (hc : ∀ i, (if b i then 2 * (L i).mass else 0) ≤ c i) :
    (∑ u, (traceGauge m).size (rawTapeColumn L b e u X - rawTapeColumn L (fun _ => false) e u X)) ≤
      (∑ i, c i) * (traceGauge m).size X := by
  refine tapeColumn_sub_le _ _
    (fun i => referenced_complete _ (raw_family_complete (L i) (b i)) e e)
    (fun i => referenced_complete _ (raw_family_complete (L i) false) e e) c ?_ ?_ X
  · intro i
    apply le_trans _ (hc i)
    split
    · exact mul_nonneg (by norm_num) (L i).nonneg
    · exact le_rfl
  · intro i V
    exact (referenced_raw_budget (L i) (b i) e V).trans
      (mul_le_mul_of_nonneg_right (hc i) ((traceGauge m).nonneg V))

end Addressed

namespace FeedbackPlan
open NativeSUMRawAlphabet

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {order₀ order₁ : List I}
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}

/-- The first tape can be noisy and change the feedback distribution.
The tail bound is uniform over the raw labels of the first tape, so
the first-slot discrepancy need not be paid again through feedback.
The costs here are indexed by execution slots, before any proof that
they inject into a common physical occurrence ledger. -/
theorem runRecord_sub_le (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m)
    (c₀ : SUMClock I p order₀ → ℝ) (c₁ : SUMClock I p order₁ → ℝ)
    (hc₀ : ∀ i, (if a i then 2 * (F.first i).mass else 0) ≤ c₀ i)
    (hc₁ : ∀ u i, (if b i then 2 * (F.next u i).mass else 0) ≤ c₁ i) :
    (∑ uv, (traceGauge m).size
      (F.runRecord a b e X uv - F.runRecord (fun _ => false) (fun _ => false) e X uv)) ≤
      ((∑ i, c₀ i) + (∑ i, c₁ i)) * (traceGauge m).size X := by
  rw [Fintype.sum_prod_type]
  simp only [runRecord, runTape_sandwich]
  have h₁ (i : SUMClock I p order₁) : 0 ≤ c₁ i := by
    let u : RawHistory K₀ := fun _ => none
    apply le_trans _ (hc₁ u i)
    split
    · exact mul_nonneg (by norm_num) (F.next u i).nonneg
    · exact le_rfl
  exact bind_column_sub_le (rawTapeColumn F.first a e)
    (rawTapeColumn F.first (fun _ => false) e)
    (fun u => rawTapeColumn (F.next u) b e)
    (fun u => rawTapeColumn (F.next u) (fun _ => false) e) _ _
    (sum_nonneg fun i _ => h₁ i)
    (rawTapeColumn_contracts F.first _ e)
    (fun u => rawTapeColumn_contracts (F.next u) b e)
    (fun V => rawTapeColumn_sub_le F.first a e V c₀ hc₀)
    (fun u V => rawTapeColumn_sub_le (F.next u) b e V c₁ (hc₁ u)) X

open RecoveryFaultSets

/-- Charge the sum of actually executed marked locations by physical ID.
The disjointness premise forbids certifying two executions of one address
with a single charge. A larger circuit with reused descriptions must
first exhibit its single actual execution, not relax this premise. -/
theorem runRecord_sub_le_ledger (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    {P : Type} [DecidableEq P]
    {s₀ s₁ : Bool → OwnedRecovery.NativeSchedule I p}
    (j₀ : PairedClock s₀ order₀ ↪ P) (j₁ : PairedClock s₁ order₁ ↪ P)
    (hd : Disjoint (univ.map (sumEmbedding j₀)) (univ.map (sumEmbedding j₁)))
    (f : Finset P) (r : P → ℝ)
    (h₀ : ∀ i, (F.first i).mass ≤ r (sumEmbedding j₀ i))
    (h₁ : ∀ u i, (F.next u i).mass ≤ r (sumEmbedding j₁ i))
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m) :
    (∑ uv, (traceGauge m).size
      (F.runRecord (markOf j₀ f) (markOf j₁ f) e X uv -
        F.runRecord (fun _ => false) (fun _ => false) e X uv)) ≤
      (∑ k ∈ univ.map (sumEmbedding j₀) ∪ univ.map (sumEmbedding j₁),
        if k ∈ f then 2 * r k else 0) * (traceGauge m).size X := by
  let c (k : P) := if k ∈ f then 2 * r k else 0
  change _ ≤ (∑ k ∈ univ.map (sumEmbedding j₀) ∪ univ.map (sumEmbedding j₁), c k) * _
  rw [sum_union hd]
  simp only [sum_map]
  apply F.runRecord_sub_le _ _ e X (fun i => c (sumEmbedding j₀ i))
    (fun i => c (sumEmbedding j₁ i))
  · intro i
    by_cases hi : sumEmbedding j₀ i ∈ f
    · simpa [c, markOf, hi] using (mul_le_mul_of_nonneg_left (h₀ i) (by norm_num : (0 : ℝ) ≤ 2))
    · simp [c, markOf, hi]
  · intro u i
    by_cases hi : sumEmbedding j₁ i ∈ f
    · simpa [c, markOf, hi] using
        (mul_le_mul_of_nonneg_left (h₁ u i) (by norm_num : (0 : ℝ) ≤ 2))
    · simp [c, markOf, hi]

end FeedbackPlan
end
end FTQCLean.AharonovBenOr.NativeFlaggedSUM
