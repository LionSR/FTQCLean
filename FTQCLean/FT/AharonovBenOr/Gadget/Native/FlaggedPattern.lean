/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.PhysicalPatternMass
import FTQCLean.FT.Location.FlaggedGate

/-!
# Scalar-effect weak noise on the addressed physical clock

A jump can be a weighted Pauli, or any supported operator with the
same scalar-effect identity. The no-jump outcome of a marked gate is a
scalar multiple of that gate and hence has the required support. A mark
belongs to the physical history, not to the subsequent outcome label.
-/

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.NativeFlaggedPattern

open AddressedFaultSupport HermitianRecordChronology FlaggedWaitDeviation

variable {S : Type} [Fintype S] [DecidableEq S]
variable {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
variable {O : Type} [Fintype O]

local notation "M" => Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ

/-- A scalar total jump effect is sufficient for a supported
no-jump operation. The jump maps themselves need not coincide. -/
structure LocalFamily (g : Gate X) (O : Type) [Fintype O] where
  jump : O → M
  mass : ℝ
  nonneg : 0 ≤ mass
  le_one : mass ≤ 1
  effect : ∑ o, (jump o)ᴴ * jump o = mass • (1 : M)
  supported : ∀ o, jump o ∈ ManyBody.supportedOperators X g.ports

namespace LocalFamily

/-- Weighted port-supported unitaries, including addressed Paulis,
give a scalar jump effect without any assumption of distinct outcomes. -/
noncomputable def ofWeightedUnitary (g : Gate X) (V : O → M) (w : O → ℝ)
    (hw : ∀ o, 0 ≤ w o) (hcap : ∑ o, w o ≤ 1)
    (hV : ∀ o, (V o)ᴴ * V o = 1)
    (hSupport : ∀ o, V o ∈ ManyBody.supportedOperators X g.ports) : LocalFamily g O where
  jump o := (Real.sqrt (w o) : ℂ) • V o
  mass := ∑ o, w o
  nonneg := sum_nonneg fun o _ => hw o
  le_one := hcap
  effect := by
    have h (o : O) : (((Real.sqrt (w o) : ℂ) • V o)ᴴ) *
        ((Real.sqrt (w o) : ℂ) • V o) = w o • (1 : M) := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV o, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw o)]
      rfl
    simp_rw [h, sum_smul]
  supported o := SMulMemClass.smul_mem _ (hSupport o)

variable {g : Gate X} (L : LocalFamily g O)

/-- Exactly one physical gate, followed by either its scalar no-jump
factor or one of its port-supported jumps. -/
noncomputable def replacement : Option O → M
  | none => (Real.sqrt (1 - L.mass) : ℂ) • g.op
  | some o => L.jump o * g.op

theorem replacement_supported (o : Option O) :
    L.replacement o ∈ ManyBody.supportedOperators X g.ports := by
  cases o with
  | none => exact SMulMemClass.smul_mem _ g.supported
  | some o => exact mul_mem (L.supported o) g.supported

variable {m : ℕ} (e : Fin m ≃ ManyBody.Config X)

omit [∀ s, DecidableEq (X s)] in
private theorem place_mul (A B : M) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  rw [submatrix_mul_equiv _ _ _ e _]

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
private theorem place_star (A : M) :
    (A.submatrix e e)ᴴ = (Aᴴ).submatrix e e := by
  rw [conjTranspose_submatrix]

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
private theorem place_smul_real (r : ℝ) (A : M) :
    (r • A).submatrix e e = r • A.submatrix e e := rfl

theorem placed_ideal_isometry : (g.op.submatrix e e)ᴴ * g.op.submatrix e e = 1 := by
  have h : g.opᴴ * g.op = 1 := Matrix.mem_unitaryGroup_iff'.mp g.unitary
  rw [place_star, ← place_mul, h, submatrix_one_equiv]

theorem placed_effect :
    ∑ o, ((L.jump o).submatrix e e)ᴴ * (L.jump o).submatrix e e =
      L.mass • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  simp_rw [place_star, ← place_mul]
  have h := congrArg (fun A : M => A.submatrix e e) L.effect
  rw [place_smul_real, submatrix_one_equiv] at h
  ext i j
  simpa only [Matrix.sum_apply, submatrix_apply] using congrFun (congrFun h i) j

/-- Uniqueness of the positive root identifies the native no-jump
matrix with the one in the signed budget, including mass one. -/
theorem placed_mainWait :
    mainWait (fun o => (L.jump o).submatrix e e) =
      Real.sqrt (1 - L.mass) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have hs : 0 ≤ Real.sqrt (1 - L.mass) := Real.sqrt_nonneg _
  have hh : Real.sqrt (1 - L.mass) * Real.sqrt (1 - L.mass) = 1 - L.mass :=
    Real.mul_self_sqrt (sub_nonneg.mpr L.le_one)
  unfold mainWait
  apply CFC.sqrt_unique ?_ (smul_nonneg hs zero_le_one)
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hh,
    sub_smul, one_smul, L.placed_effect e]

/-- Every placed native outcome is the very matrix used for the signed
estimate, not just another instrument of equal total trace. -/
theorem placed_replacement (o : Option O) :
    (L.replacement o).submatrix e e =
      gateActual (g.op.submatrix e e) (fun j => (L.jump j).submatrix e e) o := by
  cases o with
  | none =>
    rw [replacement, gateActual, waitActual, L.placed_mainWait e, Matrix.smul_mul, Matrix.one_mul]
    rfl
  | some o =>
    exact place_mul e (L.jump o) g.op

theorem replacement_complete :
    ∑ o, (L.replacement o)ᴴ * L.replacement o = 1 := by
  classical
  let e' := (Fintype.equivFin (ManyBody.Config X)).symm
  have hE := (L.placed_effect e').le.trans (by
    simpa using smul_le_smul_of_nonneg_right L.le_one
      (zero_le_one : (0 : Matrix _ _ ℂ) ≤ 1))
  have h := gateActual_complete (g.op.submatrix e' e') (fun j => (L.jump j).submatrix e' e')
    (placed_ideal_isometry (g := g) e') hE
  simp_rw [← L.placed_replacement e', place_star, ← place_mul] at h
  ext i j
  simpa only [Matrix.sum_apply, submatrix_apply, Equiv.apply_symm_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq] using congrFun (congrFun h (e'.symm i)) (e'.symm j)

/-- Include zero ideal columns on the jump labels. Because both
versions use the same gate, the referenced budget applies even to
inputs entangled with the spectator. -/
theorem placed_rawBudget
    {R : Type} [Finite R] [DecidableEq R] {u : ℕ} (i : Fin u ≃ R × Fin m)
    (Y : Hermitian u) :
    ∑ o, (traceGauge u).size
      (sandwich (KrausRecordTraceNorm.referenced i i ((L.replacement o).submatrix e e)) Y -
      sandwich (KrausRecordTraceNorm.referenced i i (gateIdeal (g.op.submatrix e e) o)) Y) ≤
      2 * L.mass * (traceGauge u).size Y := by
  simp_rw [L.placed_replacement e]
  exact referencedGateRawBudget_le i i _ _ (placed_ideal_isometry (g := g) e)
    L.nonneg L.le_one (L.placed_effect e).le Y

/-- The clean outcome and the marked no-jump outcome intentionally
use the same label. The mark is supplied by the hybrid, not by the label. -/
def alignedLabel (b : Bool) : PatternLabel b (Option O) ↪ Option O := by
  cases b
  · exact ⟨fun _ => none, fun u v _ => @Subsingleton.elim Unit inferInstance u v⟩
  · exact Function.Embedding.refl _

/-- Raw column on a fixed alphabet. Marked and unmarked branches
agree on the alphabet convention even when their matrices differ. -/
noncomputable def raw (b : Bool) : Option O → M :=
  if b then L.replacement else fun o => match o with
    | none => g.op
    | some _ => 0

theorem raw_at_label (b : Bool) (x : PatternLabel b (Option O)) :
    L.raw b (alignedLabel b x) =
      (nativePatternStep b g L.replacement L.replacement_supported x).op := by
  cases b <;> rfl

theorem raw_zero_off_label (b : Bool) (o : Option O)
    (h : o ∉ Set.range (alignedLabel (O := O) b)) : L.raw b o = 0 := by
  cases b with
  | false =>
    cases o with
    | none => exact (h ⟨(), rfl⟩).elim
    | some o => rfl
  | true => exact (h ⟨o, rfl⟩).elim

/-- With this alignment the local raw comparison is small, including
the zero difference at any unmarked slot. -/
theorem raw_budget_at (b : Bool) {R : Type} [Finite R] [DecidableEq R] {u : ℕ}
    (i : Fin u ≃ R × Fin m) (Y : Hermitian u) :
    ∑ o, (traceGauge u).size
      (sandwich (KrausRecordTraceNorm.referenced i i ((L.raw b o).submatrix e e)) Y -
      sandwich (KrausRecordTraceNorm.referenced i i ((L.raw false o).submatrix e e)) Y) ≤
      (if b then 2 * L.mass else 0) * (traceGauge u).size Y := by
  cases b with
  | false => simp [traceGauge]
  | true =>
    have h (o : Option O) : (L.raw false o).submatrix e e =
        gateIdeal (g.op.submatrix e e) o := by
      cases o <;> simp [raw, gateIdeal, waitIdeal]
    simp_rw [h]
    exact L.placed_rawBudget e i Y

end LocalFamily

variable {gs : List (Gate X)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]

/-- Use the very same local families on each selected physical
occurrence. An unmarked slot is the original ideal gate. -/
noncomputable def nativePattern (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (marked : Fin gs.length → Bool) : NativeKrausPattern gs (fun i => Option (K i)) where
  marked := marked
  replacement i := (L i).replacement
  supported i := (L i).replacement_supported
  complete i _ := (L i).replacement_complete

/-- The no-jump label at a marked location does not erase the mark
when checking support against an outer physical draw. -/
theorem nativePattern_faultPorts (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (marked : Fin gs.length → Bool) (outcome : (nativePattern L marked).Outcome) (s : S) :
    s ∈ faultPorts ((nativePattern L marked).steps outcome) ↔
      ∃ i : Fin gs.length, marked i = true ∧ s ∈ gs[i].ports :=
  (nativePattern L marked).steps_faultPorts outcome s

/-- Use actual internal outcomes of the chosen hybrid. The no-jump
label may be shared across two hybrids, without identifying their kets. -/
def rawHistory (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (marked : Fin gs.length → Bool) (outcome : (nativePattern L marked).Outcome) :
    ∀ i : Fin gs.length, Option (K i) :=
  fun i => LocalFamily.alignedLabel (marked i) (outcome i)

/-- The aligned raw columns execute the native history exactly, in
the original chronological order and without any renormalization. -/
theorem chronological_rawHistory (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (marked : Fin gs.length → Bool) (outcome : (nativePattern L marked).Outcome) :
    chronologicalKraus (fun i => (L i).raw (marked i)) (rawHistory L marked outcome) =
      (nativePattern L marked).operator outcome := by
  let t (i : Fin gs.length) (x : PatternLabel (marked i) (Option (K i))) :=
    (nativePattern L marked).step i x
  have he (i : Fin gs.length) (x : PatternLabel (marked i) (Option (K i))) :
      (L i).raw (marked i) (LocalFamily.alignedLabel (marked i) x) = (t i x).op :=
    (L i).raw_at_label (marked i) x
  -- Apply the pointwise identity inside the chronological product.
  have eval_congr {n : ℕ} {A B : Fin n → Type} (P : ∀ i, A i → M) (Q : ∀ i, B i → M)
      (x : ∀ i, A i) (y : ∀ i, B i) (h : ∀ i, P i (x i) = Q i (y i)) :
      chronologicalKraus P x = chronologicalKraus Q y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [chronologicalKraus, chronologicalKraus, h 0]
      rw [ih _ _ _ _ (fun i => h i.succ)]
  calc
    _ = chronologicalKraus (fun i x => (t i x).op) outcome :=
      eval_congr _ _ _ _ (fun i => he i (outcome i))
    _ = _ := chronologicalKraus_addressed t outcome

private theorem chronological_zero_of_entry {n : ℕ} {A : Fin n → Type}
    (P : ∀ i, A i → M) (x : ∀ i, A i) (i : Fin n) (h : P i (x i) = 0) :
    chronologicalKraus P x = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i h
    · intro hz
      rw [chronologicalKraus, hz, Matrix.mul_zero]
    · intro hz
      rw [chronologicalKraus, ih _ _ j hz, Matrix.zero_mul]

/-- Every raw history not realized by this hybrid contributes zero.
In particular, padding is exact even when the ideal and marked
physical histories reuse a label. -/
theorem chronological_zero_off_rawHistory (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (marked : Fin gs.length → Bool) (x : ∀ i : Fin gs.length, Option (K i))
    (hx : x ∉ Set.range (rawHistory L marked)) :
    chronologicalKraus (fun i => (L i).raw (marked i)) x = 0 := by
  classical
  have hoff : ∃ i, x i ∉ Set.range (LocalFamily.alignedLabel (O := K i) (marked i)) := by
    by_contra! h
    choose y hy using h
    exact hx ⟨y, funext hy⟩
  obtain ⟨i, hi⟩ := hoff
  exact chronological_zero_of_entry _ _ i ((L i).raw_zero_off_label (marked i) (x i) hi)

end FTQCLean.AharonovBenOr.NativeFlaggedPattern
