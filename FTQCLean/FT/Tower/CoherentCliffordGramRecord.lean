/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordFrames

/-!
# Lemma 15.7 in Gram form: the decoded records, the Clifford symmetry, and what remains

`FTQCLean.FT.Tower.CoherentCliffordFrames` proves Theorem 15.5 (coherent noise) as a statistical
distance for every Clifford circuit `C` whose level-`L` tower satisfies `QCoh.GramDecodes C L`
(Lemma 15.7 in Gram form: the Gram form `Gram_o(ξ, ξ')` of two good fault runs is proportional to
the ideal Born probability of `o`), and proves it at level `0` and for deterministic answers. This
file reduces `GramDecodes` for random outcomes, at every level, to a single translation
invariance, by proving everything else: the decoded record distributions of the levels, the
support form on the decoded records, and the Fourier structure of Clifford record distributions.

## Main statements

* `QCoh.decT`, `QCoh.readout_towerS`: the decoder of the level-`k` records to records of `C`
  (the composite of the decoders `STower.decRecS`), through which every readout of the tower
  factors.
* `QCoh.push_recDist_of_cbadS_eq_empty` (**Lemma 14.5 and Theorem 14.6 on the records,
  iterated**): Pauli faults on a fault path with empty level-`0` image give, after the decoder,
  the ideal *record* distribution of `C` (not only its outcome distribution).
* `QCoh.recDist_pos_of_goodRun` (**Lemma 15.7 in support form, on the decoded records**): a good
  fault run has no amplitude on registers whose decoded record has ideal probability `0`.
* `QCoh.fhatSign_recDist`, `QCoh.eq_of_pos_of_fhatSign`, `QCoh.period_of_pos` (**the Clifford
  symmetry**): the Fourier coefficients of the record distribution of a Clifford circuit are `0`
  or `±1`; hence it is uniform on its support, and the difference of two records of the support is
  a period (the support is a coset of the group of periods).
* `QCoh.RecGram` (Lemma 15.7 in Gram form on the decoded records) and
  `QCoh.gramDecodes_of_recGram`: it gives `GramDecodes` for every readout.
* `QCoh.recGram_iff_spanDecodes` (**Gram form = state form**): `RecGram` holds iff every vector in
  the span of the good runs has exactly the ideal decoded record distribution, times its squared
  norm (the proportionality constant is the inner product; polarization, `QCoh.gramQ_polar`).
* `QCoh.GramPeriodic`, `QCoh.recGram_iff_periodic` (**the reduction**): given the support form and
  the Clifford symmetry, `RecGram` is *equivalent* to the invariance of the decoded Gram form of
  any two good runs under the periods of the ideal record distribution of `C`.
* `QCoh.statDist_tower_le_of_periodic`, `QCoh.exists_level_statDist_le_of_periodic`:
  **Theorem 15.5 as a statistical distance** for every Clifford circuit, random outcomes included,
  from the translation form alone.
* `QCoh.gramQ_symm`, `QCoh.gramPeriodic_of_symm` (**the symmetry criterion**): the translation
  form follows from monomial symmetries of the configurations (a permutation and phases) that shift
  the decoded record by a period and act on both good runs by the same phase.
* `QCoh.recGram_zero`, `QCoh.gramPeriodic_zero`, `QCoh.gramPeriodic_of_period_eq_zero`: the
  translation form at level `0` for every circuit, and at every level for deterministic records.

## What remains, and why it is not a statement about frames

`QCoh.GramPeriodic C L` for `L ≥ 1` and records with a nontrivial period. It cannot be derived
from the Pauli-frame or outcome-distribution facts of the library alone: two Pauli-fault branches
of the *same* outcome distribution can differ by a phase that depends on the decoded record (for
instance a `Z` fault right after a `Z` measurement multiplies the branch with outcome `b` by
`(-1)^b`), and then their Gram form is `(-1)^r P(r)`, not proportional to `P`. For good fault
paths such cross terms must be killed by the junk (syndromes and the uncorrected parts of raw
outcomes), which is information carried by amplitudes, not by frames. The intended proof is the
symmetry criterion: a period `t` of the ideal records is the record shift of a Pauli `τ` that
stabilizes the ideal state where it is inserted (for example `X` after a preparation of `|+⟩`);
its level-`L` lift, a transversal logical Pauli at the corresponding point of the level-`L`
circuit, chosen (as a representative modulo the code stabilizers) to avoid the supports of the
errors left by the two good fault paths, maps both good runs to themselves (by the frame push of
the insertion to the end) and shifts the decoded records by `t`. Formalizing it needs the
amplitude-level frame push of Pauli insertions through Clifford locations, the stabilizer of the
ideal level-`L` state at intermediate times (a lift of `STower.lift_suffixS` from record characters
to qubit Paulis), and the error support of good fault paths at a time slice of the tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, eq. (15.67)), Lemma 14.5, Theorem 14.6, Section 2.3
(the Born rule), Section 6.1 (Clifford circuits).
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower

/-! ### The decoder of the tower -/

section Decoder

variable {Out : Type}

/-- **The decoder of the level-`k` records** of the Clifford tower to records of `C`: the composite
of the decoders `STower.decRecS` of the levels. -/
noncomputable def decT (C : STower.Circuit Out) : (k : ℕ) → ((towerS C k).L → Bool) → C.L → Bool
  | 0 => fun r => r
  | k + 1 => fun r => decT C k (decRecS (towerS C k).fixC.prog (towerS C k).fixC.had
      (towerS C k).fixC.ph (towerS C k).fixC.basis false r)

/-- The readout of the level-`k` circuit is the readout of `C` after the decoder. -/
theorem readout_towerS (C : STower.Circuit Out) :
    ∀ (k : ℕ) (r : (towerS C k).L → Bool), (towerS C k).readout r = C.readout (decT C k r)
  | 0, _ => rfl
  | k + 1, _ => readout_towerS C k _

/-- **The decoded record of a configuration** of the level-`k` circuit: the decoder applied to
the record read from the register. -/
noncomputable def decQ (C : STower.Circuit Out) (k : ℕ)
    (p : Cfg (towerS C k).L (towerS C k).Q) : C.L → Bool :=
  decT C k (regRec (towerS C k).prog p.1)

theorem readQ_towerS (C : STower.Circuit Out) (k : ℕ) (p : Cfg (towerS C k).L (towerS C k).Q) :
    readQ (towerS C k) p = C.readout (decQ C k p) :=
  readout_towerS C k _

end Decoder

/-! ### The record distributions of the levels, decoded -/

section Push

variable {Out : Type}

/-- The circuit `C` with the readout `g` (the same locations). -/
def withRO {Out' : Type} (C : STower.Circuit Out) (g : (C.L → Bool) → Out') :
    STower.Circuit Out' :=
  { toHCircuit := { toCircuit := { C.toCircuit with readout := g }, had := C.had },
    ph := C.ph, dg := C.dg }

theorem bornLaw_withRO_id (C : STower.Circuit Out) (F : C.L → Fault) (r : C.L → Bool) :
    (withRO C id).bornLaw F r = C.recDist F r := by
  change (∑ r' : C.L → Bool, if r' = r then C.recDist F r' else 0) = _
  simp

/-- Summing over the fibres of `d` and then of `e` is summing over the fibres of `e ∘ d`. -/
theorem sum_ite_comp {A B C₀ M : Type*} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C₀]
    [AddCommMonoid M] (d : A → B) (e : B → C₀) (f : A → M) (c : C₀) :
    ∑ x, (if e x = c then ∑ a, (if d a = x then f a else 0) else 0) =
      ∑ a, if e (d a) = c then f a else 0 := by
  have h1 : ∀ x, (if e x = c then ∑ a, (if d a = x then f a else 0) else 0) =
      ∑ a, if d a = x ∧ e x = c then f a else 0 := by
    intro x
    split_ifs with hx
    · exact sum_congr rfl fun a _ => by simp [hx]
    · exact (sum_eq_zero fun a _ => by simp [hx]).symm
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (d a)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · exact fun h => absurd (mem_univ _) h

/-- **Lemma 14.5 and Theorem 14.6 at the level of the records, iterated**: Pauli faults confined
to a fault path of the level-`m` circuit whose level-`0` fault path is empty give, after the
decoder, the ideal record distribution of `C`. -/
theorem push_recDist_of_cbadS_eq_empty (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) :
    ∀ (m : ℕ) (Φ : Finset (towerS C m).L) (F : (towerS C m).L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadS C m Φ = ∅ → ∀ r : C.L → Bool,
        ∑ ρ, (if decT C m ρ = r then (towerS C m).recDist F ρ else 0) = C.recDist 0 r
  | 0, Φ, F, hF, h, r => by
    have hF0 : F = 0 := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    change (∑ r' : C.L → Bool, if r' = r then C.recDist 0 r' else 0) = _
    simp
  | m + 1, Φ, F, hF, h, r => by
    have hD := prepFirstH_towerS C hC m
    obtain ⟨G, hG, hlaw⟩ := bornLaw_sft (withRO (towerS C m).fixC id)
      (CSSTower.prepFirstS_fixC (towerS C m).toHCircuit.toCircuit hD.prepFirst) (Φ := Φ) hF
    have h1 := push_recDist_of_cbadS_eq_empty C hC m _ G hG h r
    have hx : ∀ x : (towerS C m).fixC.L → Bool, ∑ ρ, (if decRecS (towerS C m).fixC.prog
        (towerS C m).fixC.had (towerS C m).fixC.ph (towerS C m).fixC.basis false ρ = x then
        (towerS C (m + 1)).recDist F ρ else 0) = (towerS C m).recDist G x := by
      intro x
      have e := congrFun hlaw x
      have e1 : (withRO (towerS C m).fixC id).bornLaw G x = (towerS C m).fixC.recDist G x :=
        bornLaw_withRO_id _ G x
      rw [e1, (towerS C m).recDist_fixC hD G] at e
      rw [e]
      rfl
    refine ((sum_ite_comp (fun ρ => decRecS (towerS C m).fixC.prog (towerS C m).fixC.had
      (towerS C m).fixC.ph (towerS C m).fixC.basis false ρ) (decT C m)
      (fun ρ => (towerS C (m + 1)).recDist F ρ) r).symm.trans ?_)
    rw [← h1]
    refine sum_congr rfl fun x _ => ?_
    rw [hx x]

end Push

/-! ### Lemma 15.7 in support form, at the level of the decoded records -/

section Support

variable {Out : Type}

/-- A branch whose Kraus column does not vanish has a record of positive probability. -/
theorem recDist_pos_of_kcol_ne_zero (D : STower.Circuit Out) (F : D.L → Fault) (m : D.L → Bool)
    {u : D.Q → F2} (hu : kcol D.basis D.had D.ph D.dg F D.prog m u ≠ 0) :
    0 < D.recDist F (D.qrecord F m) := by
  have hbr : 0 < D.branchProb F m := by
    refine lt_of_lt_of_le (Complex.normSq_pos.mpr hu) ?_
    exact single_le_sum (f := fun u => Complex.normSq (D.krausOf F m u 0))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ u)
  refine lt_of_lt_of_le hbr ?_
  unfold STower.Circuit.recDist
  refine le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun m' =>
    if D.qrecord F m' = D.qrecord F m then D.branchProb F m' else 0) (fun m' _ => ?_)
    (mem_univ m))
  split_ifs
  · exact D.branchProb_nonneg F m'
  · exact le_rfl

/-- A nonzero amplitude of a fault run comes from a Pauli-fault branch on its fault path whose
record, read from the register, has positive probability. -/
theorem exists_recDist_pos_of_runC_ne_zero (D : STower.Circuit Out) {Φ : Finset D.L}
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    {p : Cfg D.L D.Q} (hp : runC D.prog M p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l ∉ Φ, F l = 0) ∧ 0 < D.recDist F (regRec D.prog p.1) := by
  have hmem := mem_span_gens_prod (H := ℂ) (β := D.basis) (had := D.had) (ph := D.ph)
    (dg := D.dg) Φ (1 : ℂ) D.prog D.nodup
    (fun l => slotOp l (M l) (fun _ => ContinuousLinearMap.id ℂ ℂ)) fun x hx =>
      ⟨fun h => ⟨fun _ => ContinuousLinearMap.id ℂ ℂ, by
        rw [(hM x hx).1 h]
        rfl⟩,
       fun h => ⟨1, fun _ => M x.1, fun _ _ => ContinuousLinearMap.id ℂ ℂ,
        fun _ b => (hM x hx).2 h b, by rw [Fin.sum_univ_one]⟩⟩
  have e := prod_slotOp_tensV (H := ℂ) M 1 D.prog
  rw [← initVec_eq_tensV] at e
  rw [show vec 0 (fun u => if u = 0 then 1 else 0) (1 : ℂ) = initVec D.L D.Q (1 : ℂ) from rfl,
    e] at hmem
  have hp' : tensV (runC D.prog M) (1 : ℂ) p ≠ 0 := by
    rw [tensV_apply, smul_eq_mul, mul_one]
    exact hp
  obtain ⟨F, m, hF, hrec, hu⟩ := exists_branch_of_mem_span hmem p hp'
  refine ⟨F, hF, ?_⟩
  have h := recDist_pos_of_kcol_ne_zero D F m hu
  rwa [show D.qrecord F m = regRec D.prog p.1 from hrec] at h

/-- **Lemma 14.5 for fault runs, at the level of the decoded records** (random outcomes
included): a good fault run of the level-`L` circuit has no component on the registers whose
decoded record has probability zero in the ideal circuit `C`. -/
theorem recDist_pos_of_goodRun (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) {ξ : Cfg (towerS C L).L (towerS C L).Q → ℂ} (hξ : ξ ∈ goodRuns C L)
    (p : Cfg (towerS C L).L (towerS C L).Q) (hp : ξ p ≠ 0) :
    0 < C.recDist 0 (decQ C L p) := by
  obtain ⟨Φ, hΦ, M, hM, rfl⟩ := hξ
  obtain ⟨F, hF, h⟩ := exists_recDist_pos_of_runC_ne_zero (towerS C L) hM hp
  rw [decQ, ← push_recDist_of_cbadS_eq_empty C hC L Φ F hF hΦ]
  refine lt_of_lt_of_le h ?_
  refine le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun ρ =>
    if decT C L ρ = decT C L (regRec (towerS C L).prog p.1) then (towerS C L).recDist F ρ
      else 0) (fun ρ _ => ?_) (mem_univ _))
  split_ifs
  · exact (towerS C L).recDist_nonneg F ρ
  · exact le_rfl

end Support

/-! ### Clifford record distributions are uniform on their support -/

section Uniform

variable {L : Type} [Fintype L] [DecidableEq L]

/-- **Fourier inversion** for functions of the records. -/
theorem sum_chiR_mul_fhat (μ : (L → Bool) → ℝ) (r : L → Bool) :
    ∑ a, chiR a r * fhat μ a = (2 : ℝ) ^ Fintype.card L * μ r := by
  simp only [fhat, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ r', ∑ a, chiR a r * (μ r' * chiR a r') = μ r' * ∑ a, chiR a (r + r') := by
    intro r'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [chiR_add]
    ring
  simp only [e, sum_chiR]
  rw [Finset.sum_eq_single r]
  · simp only [bvec_add_self, ↓reduceIte]
    ring
  · intro r' _ hr'
    have : ¬ r + r' = 0 := fun he => hr' (bvec_eq_of_add_eq_zero he).symm
    simp [this]
  · simp

/-- A distribution all of whose Fourier coefficients are `0` or `±1`. -/
def FhatSign (μ : (L → Bool) → ℝ) : Prop :=
  ∀ a, fhat μ a = 0 ∨ fhat μ a = 1 ∨ fhat μ a = -1

variable {μ : (L → Bool) → ℝ}

/-- On the support of a distribution, a character with Fourier coefficient `±1` is that
coefficient. -/
theorem chiR_eq_fhat_of_pos (h0 : ∀ r, 0 ≤ μ r) (h1 : ∑ r, μ r = 1) {a : L → Bool}
    (ha : fhat μ a = 1 ∨ fhat μ a = -1) {r : L → Bool} (hr : 0 < μ r) :
    chiR a r = fhat μ a := by
  rcases ha with ha | ha
  · have hsum : ∑ x, μ x * (1 - chiR a x) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [h1, ← fhat, ha, sub_self]
    have hnn : ∀ x, 0 ≤ μ x * (1 - chiR a x) := fun x =>
      mul_nonneg (h0 x) (by rcases chiR_pm a x with h | h <;> rw [h] <;> norm_num)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hnn x).mp hsum r (mem_univ r)
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hr.ne'
    · rw [ha]; linarith
  · have hsum : ∑ x, μ x * (1 + chiR a x) = 0 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      rw [h1, ← fhat, ha]
      ring
    have hnn : ∀ x, 0 ≤ μ x * (1 + chiR a x) := fun x =>
      mul_nonneg (h0 x) (by rcases chiR_pm a x with h | h <;> rw [h] <;> norm_num)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hnn x).mp hsum r (mem_univ r)
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hr.ne'
    · rw [ha]; linarith

theorem chiR_mul_fhat_of_pos (h0 : ∀ r, 0 ≤ μ r) (h1 : ∑ r, μ r = 1) (hs : FhatSign μ)
    (a : L → Bool) {r : L → Bool} (hr : 0 < μ r) : chiR a r * fhat μ a = fhat μ a ^ 2 := by
  rcases hs a with ha | ha
  · rw [ha]; ring
  · rw [chiR_eq_fhat_of_pos h0 h1 ha hr]; ring

/-- **A distribution with Fourier coefficients in `{0, ±1}` is uniform on its support.** -/
theorem eq_of_pos_of_fhatSign (h0 : ∀ r, 0 ≤ μ r) (h1 : ∑ r, μ r = 1) (hs : FhatSign μ)
    {r r' : L → Bool} (hr : 0 < μ r) (hr' : 0 < μ r') : μ r = μ r' := by
  have e : ∀ x, 0 < μ x → (2 : ℝ) ^ Fintype.card L * μ x = ∑ a, fhat μ a ^ 2 := fun x hx => by
    rw [← sum_chiR_mul_fhat]
    exact sum_congr rfl fun a _ => chiR_mul_fhat_of_pos h0 h1 hs a hx
  have h2 : (2 : ℝ) ^ Fintype.card L ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_left_cancel₀ h2 ((e r hr).trans (e r' hr').symm)

/-- **The difference of two points of the support is a period** of a distribution with Fourier
coefficients in `{0, ±1}`: its support is a coset of its group of periods. -/
theorem period_of_pos (h0 : ∀ r, 0 ≤ μ r) (h1 : ∑ r, μ r = 1) (hs : FhatSign μ)
    {r r' : L → Bool} (hr : 0 < μ r) (hr' : 0 < μ r') (x : L → Bool) :
    μ (x + (r + r')) = μ x := by
  have h2 : (2 : ℝ) ^ Fintype.card L ≠ 0 := pow_ne_zero _ two_ne_zero
  refine mul_left_cancel₀ h2 ?_
  rw [← sum_chiR_mul_fhat, ← sum_chiR_mul_fhat]
  refine sum_congr rfl fun a _ => ?_
  rw [chiR_add, chiR_add]
  rcases hs a with ha | ha
  · rw [ha]; ring
  · have e1 := chiR_eq_fhat_of_pos h0 h1 ha hr
    have e2 := chiR_eq_fhat_of_pos h0 h1 ha hr'
    rw [e1, e2]
    have hsq : fhat μ a * fhat μ a = 1 := by
      rcases ha with h | h <;> rw [h] <;> norm_num
    calc chiR a x * (fhat μ a * fhat μ a) * fhat μ a = chiR a x * fhat μ a := by
          rw [hsq, mul_one]

/-- **The Fourier coefficients of the record distribution of a Clifford circuit are `0` or
`±1`** (the Born rule in the Heisenberg picture: they are vacuum values of Pauli operators with a
phase, and they are real). -/
theorem fhatSign_recDist {Out : Type} (C : STower.Circuit Out) (F : C.L → Fault) :
    FhatSign (C.recDist F) := by
  intro a
  have h := C.fourier_recDist F a
  rw [C.pmatO_apply_zero] at h
  rcases hW : C.heis F a with _ | ⟨k, u, v⟩
  · rw [hW] at h
    left
    simp only at h
    exact_mod_cast h
  · rw [hW] at h
    simp only at h
    split_ifs at h with hu
    · rw [Pauli.phaseChar_apply] at h
      have hk : k.val < 4 := ZMod.val_lt k
      have hk' : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
      rcases hk' with e | e | e | e <;> rw [e] at h
      · right; left
        exact_mod_cast h.trans (pow_zero _)
      · have := congrArg Complex.im h
        simp at this
      · right; right
        have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
        rw [h2] at h
        exact_mod_cast h
      · have := congrArg Complex.im h
        simp [pow_succ] at this
    · left
      exact_mod_cast h

end Uniform

/-! ### The Gram form is sesquilinear -/

section GramAlg

variable {X R : Type} [Fintype X] [DecidableEq R] (f : X → R)

theorem gramQ_add_left (ξ η ξ' : X → ℂ) (r : R) :
    gramQ f (ξ + η) ξ' r = gramQ f ξ ξ' r + gramQ f η ξ' r := by
  simp only [gramQ, Pi.add_apply, star_add, add_mul, sum_add_distrib]

theorem gramQ_add_right (ξ ξ' η' : X → ℂ) (r : R) :
    gramQ f ξ (ξ' + η') r = gramQ f ξ ξ' r + gramQ f ξ η' r := by
  simp only [gramQ, Pi.add_apply, mul_add, sum_add_distrib]

theorem gramQ_smul_left (c : ℂ) (ξ ξ' : X → ℂ) (r : R) :
    gramQ f (c • ξ) ξ' r = star c * gramQ f ξ ξ' r := by
  simp only [gramQ, Pi.smul_apply, smul_eq_mul, star_mul', mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem gramQ_smul_right (c : ℂ) (ξ ξ' : X → ℂ) (r : R) :
    gramQ f ξ (c • ξ') r = c * gramQ f ξ ξ' r := by
  simp only [gramQ, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem gramQ_zero_left (ξ' : X → ℂ) (r : R) : gramQ f 0 ξ' r = 0 := by
  simp [gramQ]

theorem gramQ_zero_right (ξ : X → ℂ) (r : R) : gramQ f ξ 0 r = 0 := by
  simp [gramQ]

theorem gramQ_eq_sum_ite (ξ ξ' : X → ℂ) (r : R) :
    gramQ f ξ ξ' r = ∑ p, if f p = r then star (ξ p) * ξ' p else 0 := by
  rw [gramQ, sum_filter]

/-- Summed over the outcomes, the Gram form is the inner product. -/
theorem sum_gramQ [Fintype R] (ξ ξ' : X → ℂ) : ∑ r, gramQ f ξ ξ' r = ∑ p, star (ξ p) * ξ' p := by
  simp only [gramQ_eq_sum_ite]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by simp

/-- **The Gram form through a readout**: the Gram form of the outcome `o` of `g ∘ f` is the sum of
the Gram forms of the values of `f` read as `o`. -/
theorem gramQ_comp [Fintype R] {O : Type} [DecidableEq O] (g : R → O) (ξ ξ' : X → ℂ) (o : O) :
    gramQ (g ∘ f) ξ ξ' o = ∑ r, if g r = o then gramQ f ξ ξ' r else 0 := by
  simp only [gramQ_eq_sum_ite]
  exact (sum_ite_comp f g (fun p => star (ξ p) * ξ' p) o).symm

/-- **The polarization identity** for the Gram form. -/
theorem gramQ_polar (ξ ξ' : X → ℂ) (r : R) :
    4 * gramQ f ξ ξ' r = gramQ f (ξ + ξ') (ξ + ξ') r - gramQ f (ξ - ξ') (ξ - ξ') r -
      Complex.I * gramQ f (ξ + Complex.I • ξ') (ξ + Complex.I • ξ') r +
      Complex.I * gramQ f (ξ - Complex.I • ξ') (ξ - Complex.I • ξ') r := by
  simp only [gramQ_eq_sum_ite, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub,
      star_mul', Complex.star_def, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  · ring

end GramAlg

/-! ### Lemma 15.7 in Gram form, at the level of the records -/

section RecGram

variable {Out : Type}

/-- **Lemma 15.7 in Gram form, on the decoded records**: for any two good fault runs of the
level-`L` circuit, the Gram form on the decoded record `r` is proportional to the ideal
probability of `r`. It is `QCoh.GramDecodes` for the identity readout. -/
def RecGram (C : STower.Circuit Out) (L : ℕ) : Prop :=
  ∀ ξ ∈ goodRuns C L, ∀ ξ' ∈ goodRuns C L, ∃ c : ℂ, ∀ r,
    gramQ (decQ C L) ξ ξ' r = c * C.recDist 0 r

/-- A period of a function of the records. -/
def IsPeriod {L : Type} (μ : (L → Bool) → ℝ) (t : L → Bool) : Prop :=
  ∀ x, μ (x + t) = μ x

/-- **The remaining step of Lemma 15.7** (the translation form): the decoded Gram form of any two
good fault runs is invariant under the periods of the ideal record distribution of `C`. -/
def GramPeriodic (C : STower.Circuit Out) (L : ℕ) : Prop :=
  ∀ ξ ∈ goodRuns C L, ∀ ξ' ∈ goodRuns C L, ∀ t, IsPeriod (C.recDist 0) t → ∀ r,
    gramQ (decQ C L) ξ ξ' (r + t) = gramQ (decQ C L) ξ ξ' r

/-- **The support form on the decoded records**: the Gram form of two good fault runs vanishes on
the records of probability zero. -/
theorem gramQ_decQ_eq_zero (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ)
    {ξ ξ' : Cfg (towerS C L).L (towerS C L).Q → ℂ} (hξ : ξ ∈ goodRuns C L)
    {r : C.L → Bool} (hr : C.recDist 0 r = 0) : gramQ (decQ C L) ξ ξ' r = 0 := by
  refine sum_eq_zero fun p hp => ?_
  by_cases h0 : ξ p = 0
  · rw [h0, star_zero, zero_mul]
  · have := recDist_pos_of_goodRun C hC L hξ p h0
    rw [(mem_filter.mp hp).2, hr] at this
    exact absurd this (lt_irrefl _)

/-- **A function vanishing off the support of a Clifford record distribution and invariant under
its periods is proportional to it.** -/
theorem exists_eq_mul_of_period {L : Type} [Fintype L] [DecidableEq L] {μ : (L → Bool) → ℝ}
    (h0 : ∀ r, 0 ≤ μ r) (h1 : ∑ r, μ r = 1) (hs : FhatSign μ) (G : (L → Bool) → ℂ)
    (hsupp : ∀ r, μ r = 0 → G r = 0) (hper : ∀ t, IsPeriod μ t → ∀ r, G (r + t) = G r) :
    ∃ c : ℂ, ∀ r, G r = c * μ r := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, 0 < μ r₀ := by
    by_contra hc
    push Not at hc
    have : ∑ r, μ r = 0 := sum_eq_zero fun r _ => le_antisymm (hc r) (h0 r)
    rw [h1] at this
    exact one_ne_zero this
  refine ⟨G r₀ / μ r₀, fun r => ?_⟩
  rcases (h0 r).eq_or_lt with hr | hr
  · rw [hsupp r hr.symm, ← hr, Complex.ofReal_zero, mul_zero]
  · have hp : IsPeriod μ (r₀ + r) := fun x => period_of_pos h0 h1 hs hr₀ hr x
    have e : r₀ + (r₀ + r) = r := by rw [← add_assoc, bvec_add_self, zero_add]
    have hG : G r = G r₀ := by rw [← e]; exact hper _ hp r₀
    have hμ : μ r = μ r₀ := eq_of_pos_of_fhatSign h0 h1 hs hr hr₀
    have hne : (μ r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    rw [hG, hμ, div_mul_cancel₀ _ hne]

/-- **The translation form gives Lemma 15.7 on the decoded records.** -/
theorem recGram_of_periodic (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) (hP : GramPeriodic C L) : RecGram C L := fun ξ hξ ξ' hξ' =>
  exists_eq_mul_of_period (C.recDist_nonneg 0) (C.sum_recDist 0) (fhatSign_recDist C 0) _
    (fun _ hr => gramQ_decQ_eq_zero C hC L hξ hr) (hP ξ hξ ξ' hξ')

/-- Conversely, Lemma 15.7 on the decoded records is invariant under the periods: the translation
form is exactly what remains. -/
theorem periodic_of_recGram (C : STower.Circuit Out) (L : ℕ) (h : RecGram C L) :
    GramPeriodic C L := by
  intro ξ hξ ξ' hξ' t ht r
  obtain ⟨c, hc⟩ := h ξ hξ ξ' hξ'
  rw [hc, hc, ht r]

theorem recGram_iff_periodic (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) : RecGram C L ↔ GramPeriodic C L :=
  ⟨periodic_of_recGram C L, recGram_of_periodic C hC L⟩

/-- **Lemma 15.7 on the decoded records gives Lemma 15.7 for every readout.** -/
theorem gramDecodes_of_recGram [DecidableEq Out] (C : STower.Circuit Out) (L : ℕ)
    (h : RecGram C L) : GramDecodes C L := by
  intro ξ hξ ξ' hξ'
  obtain ⟨c, hc⟩ := h ξ hξ ξ' hξ'
  refine ⟨c, fun o => ?_⟩
  have e : readQ (towerS C L) = C.readout ∘ decQ C L := funext (readQ_towerS C L)
  rw [e, gramQ_comp, STower.Circuit.bornLaw, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [hc]
  · simp

/-- **Theorem 15.5 as a statistical distance, from the translation form of Lemma 15.7.** -/
theorem statDist_tower_le_of_periodic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Out] [DecidableEq Out] [Nontrivial H] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) (hP : GramPeriodic C L) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric) (hB : N.BathIndep) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw
        0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1)) :=
  statDist_tower_le_of_gramDecodes C L
    (gramDecodes_of_recGram C L (recGram_of_periodic C hC L hP)) hq₀ hsmall hth N hN hB h₀ hn₀

/-- **Theorem 15.5 as a statistical distance, the threshold, from the translation form of
Lemma 15.7.** -/
theorem exists_level_statDist_le_of_periodic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype Out] [DecidableEq Out] [Nontrivial H]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {L₁ : ℕ}
    (hP : ∀ L ≥ L₁, GramPeriodic C L) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ ε :=
  exists_level_statDist_le_of_gramDecodes C
    (fun L hL => gramDecodes_of_recGram C L (recGram_of_periodic C hC L (hP L hL))) hq₀ hlt hε

/-- **Lemma 15.7 in state form**: every vector in the span of the good fault runs of the level-`L`
circuit has exactly the ideal decoded record distribution, scaled by its squared norm. -/
def SpanDecodes (C : STower.Circuit Out) (L : ℕ) : Prop :=
  ∀ v ∈ Submodule.span ℂ (goodRuns C L), ∀ r,
    gramQ (decQ C L) v v r = (∑ p, star (v p) * v p) * C.recDist 0 r

theorem gram_span_left (C : STower.Circuit Out) (L : ℕ) (h : RecGram C L)
    {ξ' : Cfg (towerS C L).L (towerS C L).Q → ℂ} (hξ' : ξ' ∈ goodRuns C L)
    {v : Cfg (towerS C L).L (towerS C L).Q → ℂ} (hv : v ∈ Submodule.span ℂ (goodRuns C L)) :
    ∃ c : ℂ, ∀ r, gramQ (decQ C L) v ξ' r = c * C.recDist 0 r := by
  induction hv using Submodule.span_induction with
  | mem ξ hξ => exact h ξ hξ ξ' hξ'
  | zero => exact ⟨0, fun r => by rw [gramQ_zero_left, zero_mul]⟩
  | add v w _ _ hv hw =>
    obtain ⟨c, hc⟩ := hv
    obtain ⟨d, hd⟩ := hw
    exact ⟨c + d, fun r => by rw [gramQ_add_left, hc, hd, add_mul]⟩
  | smul a v _ hv =>
    obtain ⟨c, hc⟩ := hv
    exact ⟨star a * c, fun r => by rw [gramQ_smul_left, hc, mul_assoc]⟩

theorem gram_span (C : STower.Circuit Out) (L : ℕ) (h : RecGram C L)
    {v : Cfg (towerS C L).L (towerS C L).Q → ℂ} (hv : v ∈ Submodule.span ℂ (goodRuns C L))
    {w : Cfg (towerS C L).L (towerS C L).Q → ℂ} (hw : w ∈ Submodule.span ℂ (goodRuns C L)) :
    ∃ c : ℂ, ∀ r, gramQ (decQ C L) v w r = c * C.recDist 0 r := by
  induction hw using Submodule.span_induction with
  | mem ξ hξ => exact gram_span_left C L h hξ hv
  | zero => exact ⟨0, fun r => by rw [gramQ_zero_right, zero_mul]⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨c, hc⟩ := hw
    obtain ⟨d, hd⟩ := hw'
    exact ⟨c + d, fun r => by rw [gramQ_add_right, hc, hd, add_mul]⟩
  | smul a w _ hw =>
    obtain ⟨c, hc⟩ := hw
    exact ⟨a * c, fun r => by rw [gramQ_smul_right, hc, mul_assoc]⟩

/-- The constant of a Gram form proportional to the ideal record distribution is the inner
product. -/
theorem const_eq_inner (C : STower.Circuit Out) (L : ℕ)
    {v w : Cfg (towerS C L).L (towerS C L).Q → ℂ} {c : ℂ}
    (hc : ∀ r, gramQ (decQ C L) v w r = c * C.recDist 0 r) : c = ∑ p, star (v p) * w p := by
  rw [← sum_gramQ (decQ C L)]
  simp only [hc]
  rw [← mul_sum, ← Complex.ofReal_sum, C.sum_recDist 0, Complex.ofReal_one, mul_one]

/-- **Lemma 15.7 in Gram form is Lemma 15.7 in state form** (on the decoded records): the Gram
form of any two good runs is proportional to the ideal record distribution if and only if every
vector in the span of the good runs has the ideal decoded record distribution. The proportionality
constant is then the inner product. -/
theorem recGram_iff_spanDecodes (C : STower.Circuit Out) (L : ℕ) :
    RecGram C L ↔ SpanDecodes C L := by
  constructor
  · intro h v hv r
    obtain ⟨c, hc⟩ := gram_span C L h hv hv
    rw [hc, const_eq_inner C L hc]
  · intro h ξ hξ ξ' hξ'
    have m := fun x (hx : x ∈ goodRuns C L) => Submodule.subset_span (R := ℂ) hx
    have h1 := h _ (Submodule.add_mem _ (m ξ hξ) (m ξ' hξ'))
    have h2 := h _ (Submodule.sub_mem _ (m ξ hξ) (m ξ' hξ'))
    have h3 := h _ (Submodule.add_mem _ (m ξ hξ) (Submodule.smul_mem _ Complex.I (m ξ' hξ')))
    have h4 := h _ (Submodule.sub_mem _ (m ξ hξ) (Submodule.smul_mem _ Complex.I (m ξ' hξ')))
    refine ⟨((∑ p, star ((ξ + ξ') p) * (ξ + ξ') p) - (∑ p, star ((ξ - ξ') p) * (ξ - ξ') p) -
      Complex.I * (∑ p, star ((ξ + Complex.I • ξ') p) * (ξ + Complex.I • ξ') p) +
      Complex.I * (∑ p, star ((ξ - Complex.I • ξ') p) * (ξ - Complex.I • ξ') p)) / 4,
      fun r => ?_⟩
    have hp := gramQ_polar (decQ C L) ξ ξ' r
    rw [h1, h2, h3, h4] at hp
    have h4' : (4 : ℂ) ≠ 0 := by norm_num
    rw [div_mul_eq_mul_div, eq_div_iff h4', mul_comm, hp]
    ring

/-- **Lemma 15.7 on the decoded records at level `0`**, for every Clifford circuit (random
outcomes included): every good run is the ideal run, whose Gram form is the ideal record
distribution. -/
theorem recGram_zero (C : STower.Circuit Out) : RecGram C 0 := by
  have key : ∀ ξ ∈ goodRuns C 0, ξ = runC C.prog (idealM C) := by
    rintro ξ ⟨Φ, hΦ, M, hM, rfl⟩
    change Φ = ∅ at hΦ
    subst hΦ
    exact runC_congr fun x hx => ((hM x hx).1 (notMem_empty _)).trans (idealM_eq C hx).symm
  intro ξ hξ ξ' hξ'
  refine ⟨1, fun r => ?_⟩
  rw [key ξ hξ, key ξ' hξ', one_mul, ← bornLaw_withRO_id]
  exact gramQ_ideal (withRO C id) r

/-- The translation form holds at level `0` (so its hypotheses are satisfiable for every circuit,
random outcomes included). -/
theorem gramPeriodic_zero (C : STower.Circuit Out) : GramPeriodic C 0 :=
  periodic_of_recGram C 0 (recGram_zero C)

/-- The translation form holds at every level if the ideal record distribution has no period but
`0` (a deterministic record). -/
theorem gramPeriodic_of_period_eq_zero (C : STower.Circuit Out) (L : ℕ)
    (h : ∀ t, IsPeriod (C.recDist 0) t → t = 0) : GramPeriodic C L := by
  intro ξ _ ξ' _ t ht r
  rw [h t ht, add_zero]

/-! ### The symmetry criterion -/

/-- **A monomial symmetry shifts the Gram form**: if a permutation `σ` of the configurations shifts
the decoded record by `t`, the Gram form of the vectors `p ↦ ω p ξ (σ p)` (`ω` of modulus one) at
`r` is the Gram form of `ξ` at `r + t`. -/
theorem gramQ_symm {X L₀ : Type} [Fintype X] [Fintype L₀] (f : X → L₀ → Bool) (σ : X ≃ X)
    (ω : X → ℂ) (hω : ∀ p, star (ω p) * ω p = 1) (t : L₀ → Bool) (hσ : ∀ p, f (σ p) = f p + t)
    (ξ ξ' : X → ℂ) (r : L₀ → Bool) :
    gramQ f (fun p => ω p * ξ (σ p)) (fun p => ω p * ξ' (σ p)) r = gramQ f ξ ξ' (r + t) := by
  simp only [gramQ_eq_sum_ite]
  refine (Fintype.sum_equiv σ _ _ fun p => ?_)
  have e : f p = r ↔ f (σ p) = r + t := by
    rw [hσ]
    constructor
    · rintro rfl; rfl
    · intro h
      have := congrArg (· + t) h
      simp only [add_assoc, bvec_add_self, add_zero] at this
      exact this
  by_cases h : f p = r
  · simp only [h, e.mp h, ↓reduceIte]
    rw [star_mul', mul_mul_mul_comm, hω, one_mul]
  · have h' : ¬ f (σ p) = r + t := fun h' => h (e.mpr h')
    simp only [h, h', ↓reduceIte]

/-- **The symmetry form of the remaining step**: if, for every period `t` of the ideal record
distribution and any two good runs, a monomial symmetry shifting the decoded records by `t` maps
both runs to the same multiple of a phase, the translation form of Lemma 15.7 holds. -/
theorem gramPeriodic_of_symm (C : STower.Circuit Out) (L : ℕ)
    (h : ∀ ξ ∈ goodRuns C L, ∀ ξ' ∈ goodRuns C L, ∀ t, IsPeriod (C.recDist 0) t →
      ∃ (σ : Cfg (towerS C L).L (towerS C L).Q ≃ Cfg (towerS C L).L (towerS C L).Q)
        (ω : Cfg (towerS C L).L (towerS C L).Q → ℂ) (κ : ℂ),
        (∀ p, star (ω p) * ω p = 1) ∧ (∀ p, decQ C L (σ p) = decQ C L p + t) ∧
        star κ * κ = 1 ∧ (fun p => ω p * ξ (σ p)) = κ • ξ ∧
        (fun p => ω p * ξ' (σ p)) = κ • ξ') :
    GramPeriodic C L := by
  intro ξ hξ ξ' hξ' t ht r
  obtain ⟨σ, ω, κ, hω, hσ, hκ, e, e'⟩ := h ξ hξ ξ' hξ' t ht
  have := gramQ_symm (decQ C L) σ ω hω t hσ ξ ξ' r
  rw [e, e', gramQ_smul_left, gramQ_smul_right, ← mul_assoc, hκ, one_mul] at this
  exact this.symm

end RecGram

end QCoh
