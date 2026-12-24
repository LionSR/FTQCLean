/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PrivateReports
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Order

/-!
# Clean extraction with a reserve block

Extraction without faults, the choice between acceptance and a reserve block, and the joint output
of that stage.
-/

/-!
## Clean uniform SUM extraction with complete raw reports

A clean target amplitude is evaluated at the inverse SUM coordinate. For a uniform
kernel target, each fixed raw word therefore multiplies data amplitudes by a
constant on one syndrome fiber and zero elsewhere. Repeating extraction without
modifying the data yields one *common* syndrome on every nonzero branch, even for
data entangled with another register. No independence of input errors is assumed.
-/

namespace FTQCLean.AharonovBenOr.CleanRawSyndromeInstrument

open scoped BigOperators Matrix ComplexOrder

variable {W S B R : Type*} [AddCommGroup W] [AddCommGroup S]

variable (check : W →+ S)

/-- Pointwise action of the clean controlled addition on a data wavefunction
with a product target. The input target label is raw minus data. -/
def sumAmplitude (target : W → ℂ) (ψ : W × R → ℂ) (raw : W) (x : W × R) : ℂ :=
  target (raw - x.1) * ψ x

open Classical in
/-- Uniform target on the kernel of the classical check. -/
noncomputable def target (c : ℂ) (x : W) : ℂ :=
  if check x = 0 then c else 0

open Classical in
theorem target_sub (c : ℂ) (raw x : W) :
    target check c (raw - x) = if check raw = check x then c else 0 := by
  simp [target, map_sub, sub_eq_zero]

theorem sumAmplitude_ne_zero_common {c : ℂ} {ψ : W × R → ℂ}
    {raw : W} {x : W × R} (h : sumAmplitude (target check c) ψ raw x ≠ 0) :
    check raw = check x.1 := by
  by_contra hn
  apply h
  simp [sumAmplitude, target_sub, hn]

section Repeated

variable [Fintype B]

/-- Diagonal multiplier for a complete fixed tuple of private raw words. -/
noncomputable def rawMultiplier (c : ℂ) (raw : B → W) (x : W) : ℂ :=
  ∏ b : B, target check c (raw b - x)

open Classical in
theorem rawMultiplier_eq (c : ℂ) (raw : B → W) (x : W) :
    rawMultiplier check c raw x =
      if ∀ b, check (raw b) = check x then c ^ Fintype.card B else 0 := by
  classical
  by_cases h : ∀ b, check (raw b) = check x
  · simp [rawMultiplier, target_sub, h]
  · obtain ⟨b, hb⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [target_sub, hb])

/-- Incompatible reports vanish as an operator, including on entangled inputs. -/
theorem incompatible_multiplier (c : ℂ) (raw : B → W) {b b' : B}
    (h : check (raw b) ≠ check (raw b')) (x : W) :
    rawMultiplier check c raw x = 0 := by
  classical
  rw [rawMultiplier_eq]
  exact ite_eq_right (fun hs => h ((hs b).trans (hs b').symm))

theorem common_coset_of_ne_zero {c : ℂ} {raw : B → W} {x : W}
    (h : rawMultiplier check c raw x ≠ 0) (b : B) :
    raw b - x ∈ check.ker := by
  classical
  change check (raw b - x) = 0
  rw [map_sub, sub_eq_zero]
  by_contra hn
  apply h
  rw [rawMultiplier_eq]
  exact ite_eq_right (fun hs => hn (hs b))

/-- A lane decision based only on the syndrome has the same value in
every lane on the support of a fixed-word branch. -/
theorem common_private_decision {D : Type*} (decideReport : S → D)
    {c : ℂ} {raw : B → W} {x : W}
    (h : rawMultiplier check c raw x ≠ 0) (b : B) :
    decideReport (check (raw b)) = decideReport (check x) := by
  have hh : check (raw b - x) = 0 := common_coset_of_ne_zero check h b
  rw [map_sub, sub_eq_zero] at hh
  rw [hh]

/-- Unnormalized complete-report branch on a joint data-reference operator. -/
noncomputable def branch (c : ℂ) (raw : B → W)
    (ρ : Matrix (W × R) (W × R) ℂ) : Matrix (W × R) (W × R) ℂ :=
  fun i j => rawMultiplier check c raw i.1 * ρ i j * star (rawMultiplier check c raw j.1)

theorem incompatible_branch (c : ℂ) (raw : B → W) {b b' : B}
    (h : check (raw b) ≠ check (raw b')) (ρ : Matrix (W × R) (W × R) ℂ) :
    branch check c raw ρ = 0 := by
  ext i j
  simp [branch, incompatible_multiplier check c raw h]

theorem branch_support (c : ℂ) (raw : B → W) (ρ : Matrix (W × R) (W × R) ℂ)
    {i j : W × R} (b : B) (h : check (raw b) ≠ check i.1 ∨ check (raw b) ≠ check j.1) :
    branch check c raw ρ i j = 0 := by
  classical
  rcases h with hi | hj
  · have hh : ¬ ∀ a, check (raw a) = check i.1 := fun hs => hi (hs b)
    simp [branch, rawMultiplier_eq, hh]
  · have hh : ¬ ∀ a, check (raw a) = check j.1 := fun hs => hj (hs b)
    simp [branch, rawMultiplier_eq, hh]

variable [Fintype W]

omit [Fintype B] in
open Classical in
/-- The kernel cardinality gives the exact raw target normalization factor. -/
theorem target_norm_factor (c : ℂ) :
    (∑ r : W, target check c r * star (target check c r)) =
      (Fintype.card {r : W // check r = 0} : ℂ) * (c * star c) := by
  classical
  calc
    _ = ∑ r : W, if check r = 0 then c * star c else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : check r = 0 <;> simp [target, h]
    _ = ∑ _r ∈ Finset.univ.filter (fun r : W => check r = 0), c * star c :=
      (Finset.sum_filter _ _).symm
    _ = ∑ _r : {r : W // check r = 0}, c * star c := by
      simpa only [Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter
        (s := Finset.univ) (p := fun r : W => check r = 0) (fun _ => c * star c)).symm
    _ = _ := by simp [nsmul_eq_mul]

/-- Translation of the raw label is a bijection for each data word. -/
theorem translated_norm (c : ℂ) (x : W)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) :
    ∑ r : W, target check c (r - x) * star (target check c (r - x)) = 1 := by
  calc
    _ = ∑ r : W, target check c r * star (target check c r) :=
      Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
    _ = 1 := h

/-- Summing over all raw tuples gives unit total probability pointwise.
The n-fold factorization sums over the full report space, not over
a postselected set and not over an independent physical fault law. -/
theorem total_multiplier_norm [DecidableEq B] (c : ℂ) (x : W)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) :
    ∑ raw : B → W, rawMultiplier check c raw x * star (rawMultiplier check c raw x) = 1 := by
  classical
  let f : W → ℂ := fun r => target check c (r - x)
  calc
    _ = ∑ raw : B → W, ∏ b : B, f (raw b) * star (f (raw b)) := by
      apply Finset.sum_congr rfl
      intro raw _
      change (∏ b : B, f (raw b)) * (starRingEnd ℂ) (∏ b : B, f (raw b)) = _
      rw [map_prod, Finset.prod_mul_distrib]
      rfl
    _ = ∏ _b : B, ∑ r : W, f r * star (f r) :=
      (Fintype.prod_sum (κ := fun _ : B => W) (fun _ r => f r * star (f r))).symm
    _ = 1 := by
      have hh : ∑ r : W, f r * star (f r) = 1 := translated_norm check c x h
      rw [hh]
      exact Finset.prod_const_one

omit [Fintype W] in
theorem branch_posSemidef [Finite W] {c : ℂ} {raw : B → W}
    {ρ : Matrix (W × R) (W × R) ℂ} (h : ρ.PosSemidef) [Finite R] :
    (branch check c raw ρ).PosSemidef := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let : Fintype R := Fintype.ofFinite R
  let D : Matrix (W × R) (W × R) ℂ := Matrix.diagonal
    (fun x => rawMultiplier check c raw x.1)
  have he : D * ρ * Dᴴ = branch check c raw ρ := by
    ext i j
    rw [show Dᴴ = Matrix.diagonal (fun x => star (rawMultiplier check c raw x.1)) by
      exact Matrix.diagonal_conjTranspose _]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [← he]
  simpa only [Matrix.conjTranspose_conjTranspose] using h.conjTranspose_mul_mul_same Dᴴ

/-- Exact, non-postselected trace preservation for the complete instrument. -/
theorem sum_branch_trace [DecidableEq B] [Fintype R] (c : ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) :
    ∑ raw : B → W, (branch check c raw ρ).trace = ρ.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, branch]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (∑ raw : B → W, rawMultiplier check c raw i.1 *
        star (rawMultiplier check c raw i.1)) * ρ i i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ρ i i := by rw [total_multiplier_norm check c i.1 h, one_mul]

open Classical in
/-- Keeping no raw outcomes retains the full joint matrix block within a
syndrome, and removes only cross-syndrome coherences. -/
theorem sum_branch_entry [DecidableEq B] [Nonempty B] (c : ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) (i j : W × R) :
    (∑ raw : B → W, branch check c raw ρ i j) =
      if check i.1 = check j.1 then ρ i j else 0 := by
  classical
  by_cases hs : check i.1 = check j.1
  · have hm (raw : B → W) :
        rawMultiplier check c raw j.1 = rawMultiplier check c raw i.1 := by
      simp only [rawMultiplier_eq, hs]
    calc
      _ = (∑ raw : B → W, rawMultiplier check c raw i.1 *
          star (rawMultiplier check c raw i.1)) * ρ i j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro raw _
        rw [branch, hm raw]
        ring
      _ = _ := by rw [total_multiplier_norm check c i.1 h, one_mul, ite_eq_left hs]
  · rw [ite_eq_right hs]
    obtain ⟨b⟩ := ‹Nonempty B›
    apply Finset.sum_eq_zero
    intro raw _
    apply branch_support check c raw ρ b
    by_cases hr : check (raw b) = check i.1
    · exact Or.inr (fun hr' => hs (hr.symm.trans hr'))
    · exact Or.inl hr

end Repeated

end FTQCLean.AharonovBenOr.CleanRawSyndromeInstrument

/-!
## Joint output of a clean accept-or-swap stage

The accepted action translates the data and leaves the reserve untouched.
The rejected action swaps the data into the outgoing garbage register,
leaving the reserve in the output. The reference is never acted on.
-/

namespace FTQCLean.AharonovBenOr.CleanReserveOutput

open scoped BigOperators Matrix ComplexOrder

variable {W R : Type*} [AddCommGroup W]

/-- The selected data shift or reserve swap. The second returned word is
retained here; discarding it is a separate operation at the output cut. -/
def wireAction (reject : Bool) (leader : W) : W × W ≃ W × W :=
  if reject then Equiv.prodComm W W else (Equiv.subRight leader).prodCongr (Equiv.refl W)

@[simp] theorem wireAction_accept (l : W) (x b : W) :
    wireAction false l (x, b) = (x - l, b) := rfl

@[simp] theorem wireAction_reject (l : W) (x b : W) :
    wireAction true l (x, b) = (b, x) := rfl

@[simp] theorem wireAction_inv_accept (l : W) (x b : W) :
    (wireAction false l).symm (x, b) = (x + l, b) := rfl

@[simp] theorem wireAction_inv_reject (l : W) (x b : W) :
    (wireAction true l).symm (x, b) = (b, x) := rfl

variable [Fintype W]

/-- The original reserve density may have coherence between codewords. -/
def reserveDensity (v : W → ℂ) : Matrix W W ℂ :=
  fun i j => v i * star (v j)

/-- Discard the second physical word *after* applying the reversible action.
Indices of the input operator are (data, reference). -/
noncomputable def output (reject : Bool) (l : W) (v : W → ℂ)
    (ρ : Matrix (W × R) (W × R) ℂ) : Matrix (W × R) (W × R) ℂ :=
  fun i j => ∑ z : W,
    let a := (wireAction reject l).symm (i.1, z)
    let b := (wireAction reject l).symm (j.1, z)
    reserveDensity v a.2 b.2 * ρ (a.1, i.2) (b.1, j.2)

/-- Reduced reference matrix before the swap; no reference dephasing. -/
noncomputable def referenceMarginal
    (ρ : Matrix (W × R) (W × R) ℂ) : Matrix R R ℂ :=
  fun i j => ∑ z : W, ρ (z, i) (z, j)

/-- Acceptance preserves data-reference coherences up to a single translation. -/
theorem output_accept (l : W) (v : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) (i j : W × R) :
    output false l v ρ i j = ρ (i.1 + l, i.2) (j.1 + l, j.2) := by
  simp only [output, wireAction_inv_accept, reserveDensity, ← Finset.sum_mul, hv, one_mul]

/-- Rejection outputs the reserve, tensored with the entire reference marginal.
The old input is discarded through the other output of the swap. -/
theorem output_reject (l : W) (v : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (i j : W × R) :
    output true l v ρ i j = reserveDensity v i.1 j.1 * referenceMarginal ρ i.2 j.2 := by
  simp only [output, wireAction_inv_reject, referenceMarginal, Finset.mul_sum]

omit [Fintype W] [AddCommGroup W] in
theorem reserveDensity_posSemidef [Finite W] (v : W → ℂ) :
    (reserveDensity v).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star v

omit [AddCommGroup W] in
theorem referenceMarginal_posSemidef {ρ : Matrix (W × R) (W × R) ℂ}
    (hρ : ρ.PosSemidef) : (referenceMarginal ρ).PosSemidef := by
  have he : referenceMarginal ρ = ∑ z : W, ρ.submatrix (fun i : R => (z, i)) (fun j => (z, j)) := by
    ext i j
    simp [referenceMarginal, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun z _ => hρ.submatrix _)

omit [AddCommGroup W] in
theorem trace_referenceMarginal [Fintype R] (ρ : Matrix (W × R) (W × R) ℂ) :
    (referenceMarginal ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, referenceMarginal, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Each deterministic report decision preserves that branch's trace, including
the rejected branch. No extra postselection is taken at the swap. -/
theorem trace_output [Fintype R] (reject : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) (ρ : Matrix (W × R) (W × R) ℂ) :
    (output reject l v ρ).trace = ρ.trace := by
  classical
  cases reject
  · simp only [Matrix.trace, Matrix.diag, output_accept l v ρ hv]
    exact Fintype.sum_equiv ((Equiv.addRight l).prodCongr (Equiv.refl R)) _ _ (fun _ => rfl)
  · calc
      _ = ∑ i : W, ∑ r : R, (v i * star (v i)) * referenceMarginal ρ r r := by
        simp only [Matrix.trace, Matrix.diag, output_reject, reserveDensity, Fintype.sum_prod_type]
      _ = (referenceMarginal ρ).trace := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hv, one_mul, Matrix.trace, Matrix.diag]
      _ = _ := trace_referenceMarginal ρ

/-- Accept and reject preserve positivity without any product assumption on
the incoming data and reference. Only the newly supplied reserve is separate. -/
theorem output_posSemidef (reject : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) {ρ : Matrix (W × R) (W × R) ℂ}
    (hρ : ρ.PosSemidef) [Finite R] : (output reject l v ρ).PosSemidef := by
  cases reject
  · convert hρ.submatrix (fun i : W × R => (i.1 + l, i.2)) using 1
    ext i j
    exact output_accept l v ρ hv i j
  · have hh := Matrix.PosSemidef.kronecker (reserveDensity_posSemidef v)
      (referenceMarginal_posSemidef hρ)
    convert hh using 1
    ext i j
    exact output_reject l v ρ i j

section Reports

open CleanRawSyndromeInstrument

variable {S B : Type*} [AddCommGroup S] [Fintype B]

variable (check : W →+ S)

/-- Acceptance on a compatible raw branch returns both indices to the zero
syndrome when the chosen leader has the reported syndrome. Rejection uses
a coded reserve. Incompatible branches already have zero weight. -/
theorem corrected_support (r : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1)
    (hcode : ∀ w, check w ≠ 0 → v w = 0)
    (c : ℂ) (raw : B → W) (ρ : Matrix (W × R) (W × R) ℂ)
    (b : B) (hl : check l = check (raw b)) {i j : W × R}
    (h : check i.1 ≠ 0 ∨ check j.1 ≠ 0) :
    output r l v (branch check c raw ρ) i j = 0 := by
  cases r
  · rw [output_accept l v _ hv]
    apply branch_support check c raw ρ b
    simpa [map_add, ← hl, eq_comm (a := check l), add_eq_right] using h
  · rw [output_reject]
    rcases h with hi | hj
    · simp [reserveDensity, hcode _ hi]
    · simp [reserveDensity, hcode _ hj]

/-- Each observed branch gives a positive joint operator after correction. -/
theorem corrected_posSemidef [Finite R] (reject : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) (c : ℂ) (raw : B → W)
    {ρ : Matrix (W × R) (W × R) ℂ} (hρ : ρ.PosSemidef) :
    (output reject l v (branch check c raw ρ)).PosSemidef :=
  output_posSemidef reject l v hv (branch_posSemidef check hρ)

/-- Correct every raw branch and sum its weight, accepting or swapping
according to any deterministic decision on the raw record. -/
theorem sum_corrected_trace [DecidableEq B] [Fintype R]
    (decision : (B → W) → Bool) (leader : (B → W) → W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1)
    (c : ℂ) (hc : ∑ z : W, target check c z * star (target check c z) = 1)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    ∑ raw : B → W, (output (decision raw) (leader raw) v (branch check c raw ρ)).trace =
      ρ.trace := by
  simp only [trace_output _ _ _ hv]
  exact sum_branch_trace check c ρ hc

end Reports

end FTQCLean.AharonovBenOr.CleanReserveOutput

/-!
## True error radii and compiled reserve selection

The compiled decision compares the minimum weight in the reported
coset with the radius. The weight of the historical error is a
separate hypothesis. The distinction applies even with perfect
syndrome targets and a clean compiled tail.
-/

section

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryCosetReserve

open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

omit [DecidableEq I] in
/-- The selected error word depends on the coset, not its representative. -/
theorem leader_eq_of_sub_mem (C : LinearCode (ZMod p) I) {v w : W} (h : v - w ∈ C) :
    correctionLeader C v = correctionLeader C w := by
  have hc : correctionCheck C *ᵥ v = correctionCheck C *ᵥ w := by
    rwa [← correctionCheck_code C, LinearCode.sub_mem_ofCheck_iff] at h
  simp only [correctionLeader, hc]

omit [DecidableEq I] in
theorem leader_weight_le (C : LinearCode (ZMod p) I) {r e : W} (h : r - e ∈ C) :
    hammingNorm (correctionLeader C r) ≤ hammingNorm e := by
  rw [leader_eq_of_sub_mem C h]
  exact LinearCode.hammingNorm_minWeightDecoder_le (H := correctionCheck C) rfl

omit [DecidableEq I] in
/-- Acceptance is exactly the existence of a nearby codeword. -/
theorem leader_within_iff (C : LinearCode (ZMod p) I) (q : ℕ) (r : W) :
    hammingNorm (correctionLeader C r) ≤ q ↔
      ∃ v ∈ C, hammingNorm (r - v) ≤ q := by
  constructor
  · intro h
    exact ⟨r - correctionLeader C r, correctionLeader_same_coset C r, by
      rwa [show r - (r - correctionLeader C r) = correctionLeader C r by abel]⟩
  · rintro ⟨v, hv, hdist⟩
    exact (leader_weight_le C (r := r) (e := r - v)
      ((show r - (r - v) = v by abel).symm ▸ hv)).trans hdist

omit [DecidableEq I] in
/-- A nonzero residual belongs to the code, even when it acts as a
nontrivial logical translation on the data. -/
theorem residual_mem (C : LinearCode (ZMod p) I) {r e : W} (h : r - e ∈ C) :
    e - correctionLeader C r ∈ C := by
  rw [show e - correctionLeader C r = (r - correctionLeader C r) - (r - e) by abel]
  exact C.sub_mem (correctionLeader_same_coset C r) h

omit [DecidableEq I] in
theorem accepted_nonzero_residual_bound (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) {r e : W}
    (h : r - e ∈ C) (ha : hammingNorm (correctionLeader C r) ≤ q)
    (hne : e ≠ correctionLeader C r) :
    D ≤ hammingNorm e + q := by
  have hv : e - correctionLeader C r ∈ C.toAddSubgroup := residual_mem C h
  have hmin := (ClassicalCode.natCast_le_minDist_addSubgroup_iff C.toAddSubgroup).mp hD
    (e - correctionLeader C r) hv (sub_ne_zero.mpr hne)
  exact hmin.trans ((hammingNorm_sub_le e (correctionLeader C r)).trans (Nat.add_le_add_left ha _))

omit [DecidableEq I] in
/-- Within the strict separation bound, any accepted shift really
equals the reconstructed leader. No inference is made outside it. -/
theorem accepted_eq_error (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) {r e : W}
    (h : r - e ∈ C) (ha : hammingNorm (correctionLeader C r) ≤ q)
    (hb : hammingNorm e + q < D) : correctionLeader C r = e := by
  by_contra hn
  exact (Nat.not_lt_of_ge (accepted_nonzero_residual_bound C hD h ha (fun h => hn h.symm))) hb

omit [DecidableEq I] in
/-- A thin shell beyond q is guaranteed to flag only when it is
strictly separated from every other codeword's accepting ball. -/
theorem reject_of_separated (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) {r e : W}
    (h : r - e ∈ C) (he : q < hammingNorm e) (hb : hammingNorm e + q < D) :
    q < hammingNorm (correctionLeader C r) := by
  by_contra! hle
  exact (Nat.not_lt_of_ge (accepted_eq_error C hD h hle hb ▸ hle)) he

omit [DecidableEq I] in
/-- Minimum-distance boundary collision. A short error and a
different physical error with the same coset give the same reports. -/
theorem accepted_collision (C : LinearCode (ZMod p) I) {q : ℕ} {v e ℓ : W}
    (hv : v ∈ C) (hv0 : v ≠ 0) (h : e = v + ℓ)
    (hℓ : hammingNorm ℓ ≤ q)
    (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    correctionLeader C e = ℓ ∧ e - correctionLeader C e = v ∧ q < hammingNorm e := by
  have hcos : e - ℓ = v := by rw [h, add_sub_cancel_right]
  have hdist : ((2 * hammingNorm ℓ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) :=
    (show ((2 * hammingNorm ℓ + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) by
      exact_mod_cast (show 2 * hammingNorm ℓ + 1 ≤ 2 * q + 1 by omega)).trans hq
  have hleader := correctionLeader_eq_error C e ℓ (hcos.symm ▸ hv) hdist
  exact ⟨hleader, by rw [hleader, hcos], by
    by_contra! hle
    have hr := accepted_eq_error C hq (r := e) (e := e) (by simp)
      (hleader.symm ▸ hℓ) (by omega)
    exact hv0 (by rw [← hcos, ← hleader, hr, sub_self])⟩

/-- Clean raw copies can report different codewords, but a common
physical shift gives all lanes the same coset leader. The result
states the actual compiled output, including the reserve exchange. -/
theorem compiled_common_coset (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x e b : W)
    (raw : I → W) (hraw : ∀ j, raw j - e ∈ C) :
    let y := schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e, b), raw))
    let l := correctionLeader C e
    ∀ j, y (PrivateReports.recoverySites (j, .data)) =
      if q < hammingNorm l then b j else x j + (e j - l j) := by
  intro y l j
  let input := RepeatedExtraction.wordBasis.symm (x + e, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input b
  have ht := congrFun (PrivateReports.reportAndUse_terminal C q order hn hall input b)
    (j, CoordinateRecovery.Port.data)
  change y (PrivateReports.recoverySites (j, .data)) =
    schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, .data) at ht
  rw [ht, CoordinateRecovery.recoverySchedule_apply order hn j (hall j)]
  have heq : correctionLeader C (fun i => input (some j, i)) = l :=
    leader_eq_of_sub_mem C (hraw j)
  have hw : coord (j, .work) = 0 := rfl
  by_cases h : q < hammingNorm l
  · have hr : coord (j, .reject) = 1 := by
      change (if q < hammingNorm (correctionLeader C (fun i => input (some j, i))) 
        then 1 else 0) = 1
      rw [heq, ite_eq_left h]
    rw [CoordinateRecovery.laneSchedule_reject j coord hr hw, Function.update_of_ne (by simp :
      (j, CoordinateRecovery.Port.data) ≠ (j, CoordinateRecovery.Port.replacement)),
      Function.update_self, ite_eq_left h]
    rfl
  · have hr : coord (j, .reject) = 0 := by
      change (if q < hammingNorm (correctionLeader C (fun i => input (some j, i))) 
        then 1 else 0) = 0
      rw [heq, ite_eq_right h]
    rw [CoordinateRecovery.laneSchedule_accept j coord hr hw, Function.update_self, ite_eq_right h]
    change (x j + e j) + -correctionLeader C (fun i => input (some j, i)) j = _
    rw [heq]
    abel

/-- In the separated shell the clean physical bank really swaps in
the reserve. This never infers rejection from large true weight alone. -/
theorem compiled_reserve_of_separated (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x e b : W)
    (raw : I → W) (hraw : ∀ j, raw j - e ∈ C)
    (he : q < hammingNorm e) (hsep : hammingNorm e + q < D) (j : I) :
    schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e, b), raw))
      (PrivateReports.recoverySites (j, .data)) = b j := by
  have hr := reject_of_separated C hD (r := e) (e := e) (by simp) he hsep
  exact (compiled_common_coset C q order hn hall x e b raw hraw j).trans (ite_eq_left hr)

/-- The accepted collision propagates through the implemented tail.
It gives an accepted code translation, not a reserve or a certified
identity on the encoded information. -/
theorem compiled_accepted_collision (C : LinearCode (ZMod p) I) {q : ℕ}
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x e b : W)
    (raw : I → W) (hraw : ∀ j, raw j - e ∈ C) {v ℓ : W}
    (hv : v ∈ C) (hv0 : v ≠ 0) (h : e = v + ℓ)
    (hℓ : hammingNorm ℓ ≤ q)
    (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) (j : I) :
    schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e, b), raw)) (PrivateReports.recoverySites (j, .data)) =
      x j + v j := by
  obtain ⟨hl, hv', _⟩ := accepted_collision C hv hv0 h hℓ hq
  refine (compiled_common_coset C q order hn hall x e b raw hraw j).trans ?_
  rw [ite_eq_right (not_lt.mpr (hl.symm ▸ hℓ))]
  exact congrArg (fun w : W => x j + w j) hv'

end FTQCLean.AharonovBenOr.RecoveryCosetReserve

end

/-!
## Physical clean extraction and the two terminal data ports

This follows the actual addressed SUMs and the private report computation.
A clean raw branch supplies the common coset premise for the terminal shift
or swap. A nonzero amplitude, not a bound on the true fault weight, is used
to establish that premise.
-/

namespace FTQCLean.AharonovBenOr.CleanNativeReserve

open Matrix FeedbackGate AddressedFaultSupport
open scoped BigOperators Matrix Kronecker
open CleanRawSyndromeInstrument CleanReserveOutput

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

/-- Two physical words, before any garbage trace. -/
def terminalWords (y : PrivateReports.Basis I p) : W × W :=
  (fun j => y (PrivateReports.recoverySites (j, .data)),
    fun j => y (PrivateReports.recoverySites (j, .replacement)))

/-- Apply the inverse actual SUM circuit to a fixed raw tuple. The
reference may already include arbitrary private spectators. -/
theorem native_raw_amplitude {R : Type} {S : Type*} [Fintype R] [DecidableEq R] [AddCommGroup S]
    (check : W →+ S) (c : ℂ) (visits : List (I × I)) (hn : visits.Nodup)
    (hall : ∀ a, a ∈ visits) (ψ : W × R → ℂ) (r : R) (x : W) (raw : I → W) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (RepeatedExtraction.addressedExtraction visits)).mulVec
      (fun z =>
        let y := RepeatedExtraction.wordBasis z.2
        (∏ j : I, target check c (y.2 j)) * ψ (y.1, z.1)))
      (r, RepeatedExtraction.wordBasis.symm (x, raw)) =
      rawMultiplier check c raw x * ψ (x, r) :=
  RepeatedExtraction.extraction_raw_branch (R := R) visits hn hall
    (fun z => (∏ j : I, target check c (z.2.2 j)) * ψ (z.2.1, z.1)) r x raw

/-- At each private lane the scheduled terminal circuit performs the
same shift or exchange. On rejection the discarded block holds the old
data, rather than a reset copy of the reserve. -/
theorem native_common_wireAction (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order) (x b : W)
    (raw : I → W) (hraw : ∀ j, raw j - x ∈ C) :
    terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw))) =
      wireAction (decide (q < hammingNorm (correctionLeader C x)))
        (correctionLeader C x) (x, b) := by
  let input := RepeatedExtraction.wordBasis.symm (x, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input b
  let l := correctionLeader C x
  have terminal := PrivateReports.reportAndUse_terminal C q order hn hall input b
  have lane (j : I) (a : CoordinateRecovery.Port) :
      schedulePerm (PrivateReports.reportAndUse C q order)
          (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, a)) =
        schedulePerm (CoordinateRecovery.laneSchedule j) coord (j, a) := by
    have h := congrFun terminal (j, a)
    change _ = schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, a) at h
    rw [CoordinateRecovery.recoverySchedule_apply order hn j (hall j)] at h
    exact h
  have heq (j : I) : correctionLeader C (raw j) = l :=
    RecoveryCosetReserve.leader_eq_of_sub_mem C (hraw j)
  have hw (j : I) : coord (j, .work) = 0 := rfl
  change _ = wireAction (decide (q < hammingNorm l)) l (x, b)
  by_cases h : q < hammingNorm l
  · have hr (j : I) : coord (j, .reject) = 1 := by
      change (if q < hammingNorm (correctionLeader C (raw j)) then 1 else 0) = 1
      rw [heq j, ite_eq_left h]
    rw [decide_eq_true h, wireAction_reject]
    apply Prod.ext
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, .data)) = b j
      rw [lane, CoordinateRecovery.laneSchedule_reject j coord (hr j) (hw j),
        Function.update_of_ne (by simp : ((j, .data) : CoordinateRecovery.Site I) ≠
          (j, .replacement)),
        Function.update_self]
      rfl
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw))
          (PrivateReports.recoverySites (j, .replacement)) = x j
      rw [lane, CoordinateRecovery.laneSchedule_reject j coord (hr j) (hw j), Function.update_self]
      rfl
  · have hr (j : I) : coord (j, .reject) = 0 := by
      change (if q < hammingNorm (correctionLeader C (raw j)) then 1 else 0) = 0
      rw [heq j, ite_eq_right h]
    rw [decide_eq_false h, wireAction_accept]
    apply Prod.ext
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw))
          (PrivateReports.recoverySites (j, .data)) = (x - l) j
      rw [lane, CoordinateRecovery.laneSchedule_accept j coord (hr j) (hw j), Function.update_self]
      change x j + -correctionLeader C (raw j) j = x j - l j
      rw [heq j, sub_eq_add_neg]
    · funext j
      change schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, b), raw))
          (PrivateReports.recoverySites (j, .replacement)) = b j
      rw [lane, CoordinateRecovery.laneSchedule_accept j coord (hr j) (hw j),
        Function.update_of_ne (by simp : ((j, .replacement) : CoordinateRecovery.Site I) ≠
          (j, .data))]
      rfl

/-- On the nonzero support of a fixed clean raw branch, the same observed
report determines both terminal words, including under rejection. -/
theorem native_raw_wireAction {S : Type*} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (raw : I → W) (j : I) (x b : W)
    (hx : rawMultiplier check c raw x ≠ 0) :
    terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw))) =
      wireAction (decide (q < hammingNorm (correctionLeader C (raw j))))
        (correctionLeader C (raw j)) (x, b) := by
  have hraw (k : I) : raw k - x ∈ C :=
    (hker _).mp (common_coset_of_ne_zero check hx k)
  rw [RecoveryCosetReserve.leader_eq_of_sub_mem C (hraw j)]
  exact native_common_wireAction C q order hn hall x b raw hraw

/-- The actual kept basis word is coded on every nonzero clean branch.
This does not require the accepted word to equal the original logical input. -/
theorem native_raw_kept_mem {S : Type*} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (raw : I → W) (j : I) (x b : W)
    (hx : rawMultiplier check c raw x ≠ 0) (hb : b ∈ C) :
    (terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)))).1 ∈ C := by
  rw [native_raw_wireAction check C hker q order hn hall c raw j x b hx]
  by_cases h : q < hammingNorm (correctionLeader C (raw j))
  · rwa [decide_eq_true h, wireAction_reject]
  · rw [decide_eq_false h, wireAction_accept]
    exact RecoveryCosetReserve.residual_mem C ((hker _).mp (common_coset_of_ne_zero check hx j))

end FTQCLean.AharonovBenOr.CleanNativeReserve
