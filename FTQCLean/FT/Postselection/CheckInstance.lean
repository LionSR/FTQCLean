/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckMagic
import Mathlib.Analysis.Complex.ExponentialBounds
import FTQCLean.FT.Postselection.SlicedBound

/-!
# Repeated check rounds of a distance-3 code: the erasure bound

**The rounds** (`CheckRound.roundDec`), on a code with distance `≥ 3` (`hd`) and a table of
least weight (`hF`): coherent single-qubit data faults `X^a Z^b`, then the ideal check
`(1 + U)/2` (`CheckFrame.CliffordCheck`), then an ideal syndrome round with a fault term and a
misreport per generator; all coefficients have modulus `≤ q`, round-dependent; accepted branch.

**The statement** (`check_rounds_bound`). Let `W` be a unitary eigenbasis of the code block in
which it is the projector onto the column `i₀`. Start in that column with no syndrome. After
any number `M` of rounds, the part of the code sector orthogonal to `i₀` has norm at most
`(256/5) (64 T q)^3` times the norm of the code sector, with `T = 4 n + r` (`locs`), for
`T q ≤ 1/128`.

**The proof.** Good configurations end in the code sector within the budget `Eb`; by FD1 and
FD2 they are slice-diagonal in the basis `W` (`cblk_good`). Bad blocks into junk need a
misreport (`cblk_eq_zero_of_nm`). Then `SlicedRounds.sliced_bound_code` applies, `η = 4 T q`.
The killed slices are exactly `0`.

**The bound is trivial in this model.** The ideal check is the last operation on the data in a
round, and on the code sector it acts as the code block (`CheckMagic.csec_zero`), the projector
onto the column `i₀`. So the component of the code sector orthogonal to `i₀` is `0` after every
round, and the left side of `check_rounds_bound` vanishes identically. A nontrivial statement
needs faults after, or inside, the check.

**What is not proved.**
* The check is ideal, not a circuit: hook errors are not modelled. They matter: with real `T`
  gates the check of Gidney–Shutty–Jones (arXiv:2409.17595) has fault distance below the code
  distance (Chan, Strikis, Sun, Cai, arXiv:2609.17706).
* The `[[7,1,3]]` instance with `U = H_XY^{⊗7}` is `CheckSteane.steane_check_bound`; it is
  subject to the same triviality.
-/

open Finset Matrix GradedCone

namespace CheckInstance

open Pauli StabCode StabilizerSectors CheckFrame CheckRound

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The tail of the configurations -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pow_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : ℝ) :
    x ^ (univ.filter p).card = ∏ i, if p i then x else 1 := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sum_prod_pow {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] (g : α → ℝ) :
    ∑ x : β → α, ∏ i, g (x i) = (∑ a, g a) ^ Fintype.card β := by
  rw [← Fintype.prod_sum (fun _ a => g a), prod_const, card_univ]

/-- The generating function of the fault count. -/
theorem sum_pow_nf (r : ℝ) :
    ∑ σ : Cfg ι κ, r ^ nf σ = (1 + 4 * r) ^ Fintype.card ι * (1 + r) ^ Fintype.card κ := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [nf, pow_add, ← mul_sum, ← sum_mul, pow_card_filter]
  rw [sum_prod_pow (fun o : Option (F2 × F2) => if o ≠ none then r else 1),
    sum_prod_pow (fun c : Fin 2 => if c ≠ 0 then r else 1)]
  simp only [Fintype.sum_option, ne_eq, reduceCtorEq, not_false_eq_true, ite_true,
    not_true_eq_false, ite_false, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul]
  norm_num

/-- **The tail**: the configurations with at least `m` faults weigh at most `e (T q)^m`. -/
theorem tail_le {q : ℝ} (hq0 : 0 ≤ q)
    (hx : (4 * Fintype.card ι + Fintype.card κ : ℝ) * q ≤ 1) (m : ℕ) :
    ∑ σ : Cfg ι κ, (if m ≤ nf σ then q ^ nf σ else 0) ≤
      Real.exp 1 * ((4 * Fintype.card ι + Fintype.card κ : ℝ) * q) ^ m := by
  set T : ℝ := 4 * Fintype.card ι + Fintype.card κ
  set x := T * q
  set r := q / x
  have hT : 0 ≤ T := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hr0 : 0 ≤ r := div_nonneg hq0 hx0
  have hr1 : r * T ≤ 1 := by
    rcases eq_or_lt_of_le hx0 with h | h
    · simp [r, ← h]
    · rw [div_mul_eq_mul_div, div_le_one h, mul_comm]
  have hterm : ∀ σ : Cfg ι κ, (if m ≤ nf σ then q ^ nf σ else 0) ≤ x ^ m * r ^ nf σ := fun σ => by
    split_ifs with h
    · rcases eq_or_lt_of_le hx0 with hz | hz
      · rcases Nat.eq_zero_or_pos (nf σ) with h0 | h0
        · rw [h0] at h ⊢; rw [Nat.le_zero.1 h]; simp
        · have hq : q = 0 ∨ T = 0 := by
            rcases mul_eq_zero.1 hz.symm with h1 | h1
            · exact Or.inr h1
            · exact Or.inl h1
          rcases hq with hq | hT0
          · rw [hq, zero_pow h0.ne']; positivity
          · -- no locations: the only configuration has no fault
            exfalso
            have h1 := card_filter_le (univ : Finset ι) fun i => σ.1 i ≠ none
            have h2 := card_filter_le (univ : Finset κ) fun j => σ.2 j ≠ 0
            have hi : Fintype.card ι = 0 := by simp only [T] at hT0; norm_cast at hT0; omega
            have hk : Fintype.card κ = 0 := by simp only [T] at hT0; norm_cast at hT0; omega
            simp only [card_univ, hi, hk] at h1 h2
            simp only [nf] at h0; omega
      · have e : q ^ nf σ = x ^ nf σ * r ^ nf σ := by
          rw [← mul_pow]; congr 1; simp only [r]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx h) (pow_nonneg hr0 _)
    · positivity
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
  rw [sum_pow_nf]
  calc (1 + 4 * r) ^ Fintype.card ι * (1 + r) ^ Fintype.card κ
      ≤ Real.exp (4 * r) ^ Fintype.card ι * Real.exp r ^ Fintype.card κ := by
        gcongr
        · linarith [Real.add_one_le_exp (4 * r)]
        · linarith [Real.add_one_le_exp r]
    _ = Real.exp (r * T) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; simp only [T]; ring
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hr1

/-- The number of data faults. -/
def nd (σ : Cfg ι κ) : ℕ := (univ.filter fun i => σ.1 i ≠ none).card

/-- The number of misreports and syndrome faults. -/
def nm (σ : Cfg ι κ) : ℕ := (univ.filter fun j => σ.2 j ≠ 0).card

omit [DecidableEq ι] [DecidableEq κ] in
theorem nf_eq (σ : Cfg ι κ) : nf σ = nd σ + nm σ := rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem norm_amp_le (P : Params ι κ) {q : ℝ} (hP : P.Bounded q) (σ : Cfg ι κ) :
    ‖amp P σ‖ ≤ q ^ nd σ := by
  rw [nd, pow_card_filter, amp, norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rcases σ.1 i with _ | ab
  · simp
  · simpa using hP.1 i ab

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem norm_chi_le (P : Params ι κ) {q : ℝ} (hP : P.Bounded q)
    (σ : Cfg ι κ) (s : κ → F2) : ‖chi P σ s‖ ≤ q ^ nm σ := by
  rw [nm, pow_card_filter, chi, norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  generalize σ.2 j = c
  fin_cases c <;> split_ifs <;> simp_all [hP.2.1 j, hP.2.2 j]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The weight of the data Pauli is at most the number of data faults. -/
theorem weight_epauli_le (σ : Cfg ι κ) : (epauli σ).weight ≤ nd σ := by
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and]
  intro hn
  have : ¬(epauli σ).x i = 0 ∨ ¬(epauli σ).z i = 0 := Symp.mem_support.1 hi
  simp [epauli, hn] at this

/-! ### Good and bad configurations -/

/-- **The fault budget** of the block from junk weight `w` to `w'`. -/
def Eb (w w' : Wt ι) : ℕ := max (3 - w.val - w'.val) (max (Nat.dist w.val w'.val) 1)

/-- A configuration is good on the block `(w', w)` if it ends in the code sector within the
budget. -/
def IsGd (w' w : Wt ι) (σ : Cfg ι κ) : Prop := w'.val = 0 ∧ nf σ < Eb w w'

instance instDecidablePredIsGd (w' w : Wt ι) : DecidablePred (IsGd (κ := κ) w' w) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

variable {lam : Type*} [Fintype lam] [DecidableEq lam] {S : StabCode ι} {F : S.Frame lam κ}
  (z : F.toLogicalFrame.ZeroState) {U : Matrix (ι → F2) (ι → F2) ℂ}
  (W : Matrix (lam → F2) (lam → F2) ℂ) (i₀ : lam → F2)

open CheckMagic SlicedRounds GradedContraction MemorylessPostselection

/-- The block of a configuration in the eigenbasis `W`. -/
noncomputable def cblk (P : Params ι κ) (σ : Cfg ι κ) (w' w : Wt ι) : Fs F w →L[ℂ] Fs F w' :=
  (rot F Wᴴ w').comp ((blk F z U P σ w' w).comp (rot F W w))

variable (F) in
/-- The good junk maps. -/
noncomputable def gsum (P : Params ι κ) (w' w : Wt ι) : V F w →L[ℂ] V F w' :=
  ∑ σ ∈ univ.filter (IsGd w' w), amp P σ • gmap (F := F) P σ w' w

variable (F) in
/-- The unique syndrome of junk weight `0`. -/
def s0 : Sec F 0 := ⟨0, jw_zero F⟩

variable (F) in
/-- **The no-fault amplitude**: the good code-to-code coefficient. -/
noncomputable def alpha (P : Params ι κ) : ℂ := gsum F P 0 0 (EuclideanSpace.single (s0 F) 1) (s0 F)

variable (F) in
/-- The normalized good part: the junk maps on the slice `i₀`, zero on the other slices. -/
noncomputable def goodS (P : Params ι κ) : (lam → F2) → ∀ w' w : Wt ι, V F w →L[ℂ] V F w' :=
  fun i w' w => if i = i₀ then (alpha F P)⁻¹ • gsum F P w' w else 0

/-- The normalized bad part. -/
noncomputable def badB (P : Params ι κ) (w' w : Wt ι) : Fs F w →L[ℂ] Fs F w' :=
  (alpha F P)⁻¹ • ∑ σ ∈ univ.filter (fun σ => ¬ IsGd w' w σ), amp P σ • cblk z (U := U) W P σ w' w

variable {z W i₀}

omit [DecidableEq ι] [DecidableEq κ] in
/-- **A good configuration acts as a phase on the logical qubits** (FD1 and FD2). -/
theorem good_hg (hF : F.IsMinWeight) (hd : S.DistGE 3) {w : Wt ι} {σ : Cfg ι κ}
    (hg : IsGd 0 w σ) (s' : Sec F 0) (hs : jw F (s'.val + F.syndrome (epauli σ)) = w.val) :
    (la F (epauli σ) s'.val).toSymp = 0 := by
  obtain rfl := sec_zero_eq F s'
  simp only [zero_add] at hs
  have h1 := jw_dist_le F hF (epauli σ) 0
  have h2 := weight_epauli_le σ
  rw [jw_zero, zero_add, hs] at h1
  refine logicalAction_toSymp_eq_zero_of_lt F hd _ _ ?_
  have h3 : F.syndrome (epauli σ) + F.syndrome (epauli σ) = 0 := by
    simpa using add_add_cancel 0 (F.syndrome (epauli σ))
  rw [zero_add, hs, h3, jw_zero]
  simp only [IsGd, Eb, lt_max_iff, nf_eq, Nat.dist] at hg
  simp only [Nat.dist] at h1
  omega

/-! ### The blocks of a round -/

variable (hF : F.IsMinWeight) (hd : S.DistGE 3) (hW : Wᴴ * W = 1)
  (hP : codeBlock F z U = W * diagonal (fun i => if i = i₀ then 1 else 0) * Wᴴ)

include hF hd hW hP in
/-- **A good configuration is slice-diagonal** in the eigenbasis `W`. -/
theorem cblk_good (P : Params ι κ) {w' w : Wt ι} {σ : Cfg ι κ} (hg : IsGd w' w σ) :
    cblk z (U := U) W P σ w' w = sliceOp fun i => if i = i₀ then gmap (F := F) P σ w' w else 0 := by
  obtain rfl : w' = 0 := Fin.ext hg.1
  exact conj_blk_zero z P hW hP σ w (good_hg hF hd hg)

include hF hd hW hP in
/-- **The round splits** into `alpha` times the sliced good part plus the bad part. -/
theorem blocks_eq (P : Params ι κ) (h0 : alpha F P ≠ 0) (w' w : Wt ι) :
    ∑ σ, amp P σ • cblk z (U := U) W P σ w' w =
      alpha F P • (sliceR (goodS F i₀ P) w' w + badB z (U := U) W P w' w) := by
  rw [← sum_filter_add_sum_filter_not univ (IsGd w' w), smul_add, badB, smul_smul,
    mul_inv_cancel₀ h0, one_smul]
  congr 1
  rw [sum_congr rfl fun σ hσ => by rw [cblk_good hF hd hW hP P (mem_filter.1 hσ).2]]
  ext X i t
  by_cases hi : i = i₀
  · simp [goodS, sliceR, sliceOp_apply, gsum, hi, smul_smul, mul_inv_cancel₀ h0]
  · simp [goodS, sliceR, sliceOp_apply, hi]

/-! ### The rounds on the rotated sectors -/

variable (W) in
/-- The sectors of a decoded state in the eigenbasis `W`. -/
noncomputable def msect (v : (lam → F2) × (κ → F2) → ℂ) : ∀ w, Fs F w :=
  fun w => rot F Wᴴ w (sect F v w)

omit [DecidableEq ι] in
theorem act_smul_ops' {E : Wt ι → Type*} [∀ w, NormedAddCommGroup (E w)]
    [∀ w, NormedSpace ℂ (E w)] (c : ℂ) (A : ∀ w' w : Wt ι, E w →L[ℂ] E w') (X : ∀ w, E w) :
    act (fun w' w => c • A w' w) X = c • act A X := by
  funext w'; simp [act, smul_sum]

include hF in
theorem msect_roundDec (h : CliffordCheck S U) (hW' : W * Wᴴ = 1) (P : Params ι κ)
    (v : (lam → F2) × (κ → F2) → ℂ) :
    msect W (roundDec F z U P v) = act (fun w' w => ∑ σ, amp P σ • cblk z (U := U) W P σ w' w)
      (msect W v) := by
  funext w'
  simp only [msect, sect_roundDec F z h hF P v, act, cblk, Finset.sum_apply, Pi.smul_apply,
    map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, rot_rot, hW', rot_one, smul_sum]
  exact sum_comm

variable (z U) in
/-- `n` rounds with parameters `Ps 0, …, Ps (n - 1)`. -/
noncomputable def rounds (Ps : ℕ → Params ι κ) :
    ℕ → ((lam → F2) × (κ → F2) → ℂ) → (lam → F2) × (κ → F2) → ℂ
  | 0, v => v
  | n + 1, v => roundDec F z U (Ps n) (rounds Ps n v)

include hF hd hW hP in
theorem msect_rounds (h : CliffordCheck S U) (hW' : W * Wᴴ = 1) (Ps : ℕ → Params ι κ)
    (h0 : ∀ r, alpha F (Ps r) ≠ 0) (v : (lam → F2) × (κ → F2) → ℂ) (n : ℕ) :
    msect W (rounds z U Ps n v) = (∏ r ∈ range n, alpha F (Ps r)) •
      run (fun r w' w => sliceR (goodS F i₀ (Ps r)) w' w + badB z (U := U) W (Ps r) w' w) 0 n
        (msect W v) := by
  induction n with
  | zero => simp [rounds, run]
  | succ n ih =>
    rw [rounds, msect_roundDec hF h hW' (Ps n),
      funext₂ fun w' w => blocks_eq hF hd hW hP (Ps n) (h0 n) w' w, act_smul_ops', ih,
      GradedContraction.act_smul, run_succ_right, zero_add, prod_range_succ, smul_smul,
      mul_comm (alpha F (Ps n))]

/-! ### The bounds -/

variable (ι κ) in
/-- The number of fault terms per round: four data Paulis per qubit, one per generator. -/
noncomputable abbrev locs : ℝ := 4 * Fintype.card ι + Fintype.card κ

omit [DecidableEq ι] [DecidableEq κ] in
/-- **A sum over configurations** whose nonzero terms have at least `m` faults and norm at most
`q` per fault is at most `e (T q)^m`. -/
theorem norm_sum_le_tail {E : Type*} [SeminormedAddCommGroup E] {q : ℝ} (hq0 : 0 ≤ q)
    (hx : locs ι κ * q ≤ 1) (s : Finset (Cfg ι κ)) (f : Cfg ι κ → E) (m : ℕ)
    (hf : ∀ σ ∈ s, f σ ≠ 0 → m ≤ nf σ ∧ ‖f σ‖ ≤ q ^ nf σ) :
    ‖∑ σ ∈ s, f σ‖ ≤ Real.exp 1 * (locs ι κ * q) ^ m := by
  classical
  refine (norm_sum_le _ _).trans ((sum_le_sum fun σ hσ => ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ s) fun σ _ _ => ?_).trans (tail_le hq0 hx m)))
  · by_cases h : f σ = 0
    · rw [h, norm_zero]; split_ifs <;> simp [pow_nonneg hq0]
    · obtain ⟨h1, h2⟩ := hf σ hσ h
      simpa only [h1, ite_true] using h2
  · split_ifs <;> simp [pow_nonneg hq0]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem norm_lph_eq_one (E : Pauli ι) (s' : κ → F2) (x' : lam → F2) : ‖lph F E s' x'‖ = 1 := by
  rw [lph, toMatrix_apply]
  split_ifs with h
  · rw [norm_mul, norm_pow, norm_pow, Complex.norm_I, norm_neg, norm_one, one_pow, one_pow,
      mul_one]
  · exact absurd (add_add_cancel x' (la F E s').x).symm h

omit [DecidableEq ι] in
include hF in
theorem gmap_eq_zero (P : Params ι κ) (σ : Cfg ι κ) {w' w : Wt ι}
    (h : (epauli σ).weight < Nat.dist w'.val w.val) : gmap (F := F) P σ w' w = 0 := by
  ext f s'
  simp only [gmap, qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, zero_apply, PiLp.zero_apply]
  split_ifs with hs
  · have := jw_dist_le F hF (epauli σ) s'.val
    rw [hs, s'.property] at this
    simp only [Nat.dist] at this h
    omega
  · rfl

omit [DecidableEq ι] in
theorem norm_amp_gmap_le (P : Params ι κ) {q : ℝ} (hP : P.Bounded q) (hq0 : 0 ≤ q)
    (σ : Cfg ι κ) (w' w : Wt ι) : ‖amp P σ • gmap (F := F) P σ w' w‖ ≤ q ^ nf σ := by
  rw [norm_smul, nf_eq, pow_add]
  refine mul_le_mul (norm_amp_le P hP σ) (norm_qmap_le F _ _ _ _ (pow_nonneg hq0 _) fun s => ?_)
    (norm_nonneg _) (pow_nonneg hq0 _)
  rw [norm_mul, norm_lph_eq_one, mul_one]
  exact norm_chi_le P hP σ s

include hF in
/-- **The good junk maps are small**: `e (T q)^{|w - w'|}`. -/
theorem norm_gsum_le (P : Params ι κ) {q : ℝ} (hP : P.Bounded q) (hq0 : 0 ≤ q)
    (hx : locs ι κ * q ≤ 1) (w' w : Wt ι) :
    ‖gsum F P w' w‖ ≤ Real.exp 1 * (locs ι κ * q) ^ Nat.dist w'.val w.val := by
  refine norm_sum_le_tail hq0 hx _ _ _ fun σ _ hne => ⟨?_, norm_amp_gmap_le P hP hq0 σ w' w⟩
  by_contra hlt
  have := weight_epauli_le σ
  rw [nf_eq] at hlt
  exact hne (by rw [gmap_eq_zero hF P σ (by omega), smul_zero])

include hF in
theorem cblk_eq_zero_of_lt (P : Params ι κ) (σ : Cfg ι κ) {w' w : Wt ι}
    (h : (epauli σ).weight < Nat.dist w'.val w.val) : cblk z (U := U) W P σ w' w = 0 := by
  simp [cblk, blk, pmap_eq_zero F hF _ _ h]

/-- **A block into a junk sector needs a misreport.** -/
theorem cblk_eq_zero_of_nm (P : Params ι κ) (σ : Cfg ι κ) {w' w : Wt ι} (hw : w'.val ≠ 0)
    (hm : nm σ = 0) : cblk z (U := U) W P σ w' w = 0 := by
  have hσ : ∀ j, σ.2 j = 0 := fun j => by
    simpa using filter_eq_empty_iff.1 (card_eq_zero.1 hm) (mem_univ j)
  have hx : xsec F (chi P σ) w' = 0 := by
    ext X x' s'
    have hs : s'.val ≠ 0 := fun h0 => hw (by rw [← s'.property, h0, jw_zero])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hs
    rw [Pi.zero_apply] at hj
    simp only [xsec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, zero_apply, PiLp.zero_apply]
    rw [chi, prod_eq_zero (mem_univ j) (by simp [hσ j, hj]), zero_mul]
  simp [cblk, blk, hx]

include hW in
theorem norm_amp_cblk_le (h : CliffordCheck S U) (hW' : W * Wᴴ = 1) (P : Params ι κ) {q : ℝ}
    (hP : P.Bounded q) (hq0 : 0 ≤ q) (σ : Cfg ι κ) (w' w : Wt ι) :
    ‖amp P σ • cblk z (U := U) W P σ w' w‖ ≤ q ^ nf σ := by
  rw [norm_smul, nf_eq, pow_add]
  refine mul_le_mul (norm_amp_le P hP σ) ?_ (norm_nonneg _) (pow_nonneg hq0 _)
  have h1 := norm_rot_le F (W := Wᴴ) (by rw [conjTranspose_conjTranspose, hW']) w'
  have h2 := norm_rot_le F hW w
  have h3 := norm_blk_le F z h P σ w' w (pow_nonneg hq0 (nm σ)) (norm_chi_le P hP σ)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    zero_le_one).trans ?_
  rw [one_mul]
  calc _ ≤ q ^ nm σ * 1 := mul_le_mul h3 h2 (norm_nonneg _) (pow_nonneg hq0 _)
    _ = _ := mul_one _

/-! ### The no-fault amplitude -/

/-- The configuration with no fault. -/
def cfg0 : Cfg ι κ := (fun _ => none, fun _ => 0)

omit [DecidableEq ι] [DecidableEq κ] in
theorem eq_cfg0 {σ : Cfg ι κ} (h : nf σ = 0) : σ = cfg0 := by
  rw [nf_eq] at h
  have h1 : nd σ = 0 := by omega
  have h2 : nm σ = 0 := by omega
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simpa [cfg0] using filter_eq_empty_iff.1 (card_eq_zero.1 h1) (mem_univ i)
  · simpa [cfg0] using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ j)

omit [DecidableEq ι] in
theorem norm_term0 (P : Params ι κ) :
    ‖((amp P cfg0 • gmap (F := F) P cfg0 0 0) (EuclideanSpace.single (s0 F) 1)) (s0 F)‖ = 1 := by
  have he : epauli (cfg0 : Cfg ι κ) = 1 := rfl
  have hj : jw F ((s0 F).val + F.syndrome (epauli (cfg0 : Cfg ι κ))) = (0 : Wt ι).val := by
    rw [he]; simp [s0, jw_zero]
  simp only [FunLike.coe_smul, Pi.smul_apply, gmap, qmap, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply]
  split_ifs
  rw [sec_zero_eq F ⟨(s0 F).val + F.syndrome (epauli (cfg0 : Cfg ι κ)), hj⟩]
  simp only [amp, chi, cfg0, s0]
  simp only [prod_const_one, ↓reduceIte, Pi.zero_apply, one_mul, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, smul_eq_mul, Complex.norm_mul, norm_lph_eq_one]
  erw [PiLp.ofLp_single, Pi.single_eq_same, norm_one]

/-- **The no-fault amplitude is close to `1`.** -/
theorem norm_alpha_ge (P : Params ι κ) {q : ℝ} (hP : P.Bounded q) (hq0 : 0 ≤ q)
    (hx : locs ι κ * q ≤ 1 / 128) : 3 / 4 ≤ ‖alpha F P‖ := by
  set e := EuclideanSpace.single (s0 F) (1 : ℂ)
  have hg0 : (cfg0 : Cfg ι κ) ∈ univ.filter (IsGd (κ := κ) 0 0) :=
    mem_filter.2 ⟨mem_univ _, rfl, by simp [Eb, nf, cfg0]⟩
  have ha : alpha F P = ((amp P cfg0 • gmap (F := F) P cfg0 0 0) e) (s0 F) +
      ∑ σ ∈ (univ.filter (IsGd 0 0)).erase cfg0, ((amp P σ • gmap (F := F) P σ 0 0) e) (s0 F) := by
    rw [add_sum_erase _ (fun σ => ((amp P σ • gmap (F := F) P σ 0 0) e) (s0 F)) hg0]
    simp [alpha, gsum, e]
  have hr := norm_sum_le_tail hq0 (by linarith) ((univ.filter (IsGd (κ := κ) 0 0)).erase cfg0)
    (fun σ => ((amp P σ • gmap (F := F) P σ 0 0) e) (s0 F)) 1 fun σ hσ _ => ⟨?_, ?_⟩
  · have h1 := norm_term0 (F := F) P
    have h2 := norm_sub_le (alpha F P)
      (alpha F P - ((amp P cfg0 • gmap (F := F) P cfg0 0 0) e) (s0 F))
    rw [sub_sub_cancel, h1] at h2
    have h3 : alpha F P - ((amp P cfg0 • gmap (F := F) P cfg0 0 0) e) (s0 F) =
        ∑ σ ∈ (univ.filter (IsGd 0 0)).erase cfg0,
          ((amp P σ • gmap (F := F) P σ 0 0) e) (s0 F) := by
      rw [ha, add_sub_cancel_left]
    rw [h3] at h2
    have h4 : Real.exp 1 * (locs ι κ * q) ≤ 3 * (1 / 128) :=
      mul_le_mul Real.exp_one_lt_three.le hx (mul_nonneg (by positivity) hq0) (by norm_num)
    rw [pow_one] at hr
    linarith
  · by_contra hlt
    exact (mem_erase.1 hσ).1 (eq_cfg0 (by omega))
  · refine (PiLp.norm_apply_le _ _).trans (((amp P σ • gmap (F := F) P σ 0 0).le_opNorm e).trans ?_)
    rw [PiLp.norm_single, norm_one, mul_one]
    exact norm_amp_gmap_le P hP hq0 σ 0 0

/-! ### The hypotheses of the erasure bound -/

omit [DecidableEq ι] [DecidableEq κ] in
theorem inv_mul_le {a X x : ℝ} {D : ℕ} (hD : 1 ≤ D) (ha : 3 / 4 ≤ a) (hx : 0 ≤ x) (hX0 : 0 ≤ X)
    (hX : X ≤ Real.exp 1 * x ^ D) : a⁻¹ * X ≤ (4 * x) ^ D := by
  have h1 : a⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have h4 : (4 : ℝ) ≤ 4 ^ D := le_self_pow₀ (by norm_num) (by omega)
  have hp := pow_nonneg hx D
  have he := Real.exp_one_lt_three
  calc a⁻¹ * X ≤ 4 / 3 * (Real.exp 1 * x ^ D) := mul_le_mul h1 hX hX0 (by norm_num)
    _ ≤ 4 ^ D * x ^ D := by nlinarith
    _ = (4 * x) ^ D := (mul_pow 4 x D).symm

variable (F) in
/-- The coordinate on the code sector. -/
noncomputable def coord0 : V F 0 →L[ℂ] ℂ := EuclideanSpace.proj (s0 F)

omit [DecidableEq ι] [DecidableEq lam] in
theorem setting {q : ℝ} (hq0 : 0 ≤ q) (hx : locs ι κ * q ≤ 1 / 128) :
    Setting (V := V F) Fin.val 0 (4 * locs ι κ * q) (4 * locs ι κ * q)
      (EuclideanSpace.single (s0 F) 1) (coord0 F) where
  inj := Fin.val_injective
  wt₀ := rfl
  η0 := mul_nonneg (by positivity) hq0
  η1 := by rw [mul_assoc]; linarith
  ρ1 := by rw [mul_assoc]; linarith
  coord_smul v := by
    ext t; obtain rfl := sec_zero_eq F t
    erw [PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]; rfl
  norm_e₀ := by rw [PiLp.norm_single, norm_one]

theorem gsum_zero (P : Params ι κ) : gsum F P 0 0 = alpha F P • ContinuousLinearMap.id ℂ _ := by
  ext f t
  obtain rfl := sec_zero_eq F t
  have hf : f = f (s0 F) • EuclideanSpace.single (s0 F) (1 : ℂ) := by
    ext u; obtain rfl := sec_zero_eq F u
    erw [PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]; rfl
  conv_lhs => rw [hf]
  rw [map_smul]
  simp only [alpha, PiLp.smul_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq]
  exact mul_comm _ _

include hF in
/-- **The good slice is a good round.** -/
theorem isGood (P : Params ι κ) {q : ℝ} (hP : P.Bounded q) (hq0 : 0 ≤ q)
    (hx : locs ι κ * q ≤ 1 / 128) :
    IsGood Fin.val 0 (4 * locs ι κ * q) (4 * locs ι κ * q) (goodS F i₀ P i₀) where
  diag0 := by
    have ha := norm_alpha_ge (F := F) P hP hq0 hx
    have h0 : alpha F P ≠ 0 := fun h => by rw [h, norm_zero] at ha; norm_num at ha
    simp only [goodS, ↓reduceIte, gsum_zero, smul_smul, inv_mul_cancel₀ h0, one_smul]
  off w' w hne := by
    simp only [goodS, ↓reduceIte, norm_smul, norm_inv]
    have hD : 1 ≤ Nat.dist w'.val w.val := by
      have : w'.val ≠ w.val := fun h => hne (Fin.ext h)
      simp only [Nat.dist]; omega
    rw [Nat.dist_comm, mul_assoc]
    exact inv_mul_le hD (norm_alpha_ge P hP hq0 hx) (mul_nonneg (by positivity) hq0)
      (norm_nonneg _) (norm_gsum_le hF P hP hq0 (by linarith) w' w)
  diag w hw := by
    have : gsum F P w w = 0 := sum_eq_zero fun σ hσ => (hw (Fin.ext (mem_filter.1 hσ).2.1)).elim
    simp only [goodS, ↓reduceIte, this, smul_zero, norm_zero]
    exact mul_nonneg (by positivity) hq0

theorem killed (P : Params ι κ) {q : ℝ} (hq0 : 0 ≤ q) (i : lam → F2) (hi : i ≠ i₀) :
    Killed Fin.val (4 * locs ι κ * q) (4 * locs ι κ * q) (goodS F i₀ P i) where
  off _ _ _ := by
    simp [goodS, hi, pow_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * locs ι κ) hq0)]
  diag _ := by simp [goodS, hi, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * locs ι κ) hq0]

include hF hW in
/-- **The bad part** has the budget `max (3 - w - w', |w - w'|, 1)`. -/
theorem badBound (h : CliffordCheck S U) (hW' : W * Wᴴ = 1) (P : Params ι κ) {q : ℝ}
    (hP : P.Bounded q) (hq0 : 0 ≤ q) (hx : locs ι κ * q ≤ 1 / 128) :
    BadBound (V := V F) Fin.val (4 * locs ι κ * q) 1 3 Eb (badB z (U := U) W P) where
  ν0 := zero_le_one
  ν1 := le_rfl
  dist_le w w' := le_max_of_le_right (le_max_left _ _)
  one_le w w' := le_max_of_le_right (le_max_right _ _)
  d_le w w' := by
    have := le_max_left (3 - w.val - w'.val) (max (Nat.dist w.val w'.val) 1)
    simp only [Eb]; omega
  norm_le w' w := by
    rw [badB, norm_smul, norm_inv, one_mul, mul_assoc]
    refine inv_mul_le (le_max_of_le_right (le_max_right _ _)) (norm_alpha_ge P hP hq0 hx)
      (mul_nonneg (by positivity) hq0) (norm_nonneg _)
      (norm_sum_le_tail hq0 (by linarith) _ _ _ fun σ hσ hne => ⟨?_,
        norm_amp_cblk_le hW h hW' P hP hq0 σ w' w⟩)
    have hb := (mem_filter.1 hσ).2
    by_cases hw : w'.val = 0
    · simp only [IsGd, hw, true_and, not_lt] at hb; exact hb
    · have h1 : ¬ (epauli σ).weight < Nat.dist w'.val w.val := fun hlt =>
        hne (by rw [cblk_eq_zero_of_lt hF P σ hlt, smul_zero])
      have h2 : nm σ ≠ 0 := fun hm => hne (by rw [cblk_eq_zero_of_nm P σ hw hm, smul_zero])
      have h3 := weight_epauli_le σ
      rw [nf_eq]
      simp only [Eb, Nat.dist, max_le_iff] at h1 ⊢
      omega

/-! ### The bound -/

variable (W i₀) in
/-- The eigenvector `i₀` of the code block in decoded coordinates, with no syndrome. -/
noncomputable def magic : (lam → F2) × (κ → F2) → ℂ := fun p => if p.2 = 0 then W p.1 i₀ else 0

omit [DecidableEq ι] in
theorem msect_magic : msect (F := F) W (magic W i₀ : (lam → F2) × (κ → F2) → ℂ) =
    GradedLeakage.single (V := V F) (w₀ := 0) (msect W (magic W i₀) 0) := by
  funext w
  by_cases hw : w = 0
  · subst hw; simp [GradedLeakage.single]
  · rw [GradedLeakage.single, Pi.single_eq_of_ne hw]
    ext i t
    have ht : t.val ≠ 0 := fun h0 => hw (Fin.ext (by rw [← t.property, h0, jw_zero]; rfl))
    simp [msect, rot_apply_apply, sect, magic, ht]

omit [DecidableEq ι] in
include hW in
theorem msect_magic_ne {i : lam → F2} (hi : i ≠ i₀) :
    msect (F := F) W (magic (κ := κ) W i₀) 0 i = 0 := by
  ext t
  obtain rfl := sec_zero_eq F t
  have := congrFun (congrFun hW i) i₀
  simp only [Matrix.mul_apply, Matrix.one_apply, hi, ↓reduceIte] at this
  simp only [msect, rot_apply_apply, sect, magic, ↓reduceIte,
    conjTranspose_apply, PiLp.zero_apply]
  simpa using this

omit [DecidableEq ι] [DecidableEq lam] in
theorem qv_smul' (c : ℂ) (X : ∀ w, Fs F w) : qv i₀ (c • X) = c • qv i₀ X := by
  funext w; ext i; simp only [qv, Pi.smul_apply, PiLp.toLp_apply, PiLp.smul_apply]
  split_ifs <;> simp

include hF hd hW hP in
/-- **Repeated check rounds of a distance-3 code.** Start in the eigenvector `i₀` of the code
block, with no syndrome, and keep the accepted branch through `M` rounds. The component of the
code sector orthogonal to `i₀`, in the eigenbasis `W`, is at most
`(256/5) (64 T q)^3` times the norm of the code sector, with `T = 4 n + r`, for any `M`.

The left side is in fact `0`: the ideal check projects the code sector onto `i₀` in every round
(module docstring), so the bound holds trivially and says nothing about logical errors. -/
theorem check_rounds_bound (h : CliffordCheck S U) (hW' : W * Wᴴ = 1) (Ps : ℕ → Params ι κ)
    {q : ℝ} (hPs : ∀ r, (Ps r).Bounded q) (hq0 : 0 ≤ q) (hx : locs ι κ * q ≤ 1 / 128) (M : ℕ) :
    ‖qv i₀ (msect (F := F) W (rounds z U Ps M (magic W i₀))) 0‖ ≤
      256 / 25 * 1 * (((3 : ℕ) : ℝ) + 2) * (16 * (4 * locs ι κ * q)) ^ 3 *
        ‖sect F (rounds z U Ps M (magic W i₀)) 0‖ := by
  have h0 : ∀ r, alpha F (Ps r) ≠ 0 := fun r h' => by
    have := norm_alpha_ge (F := F) (Ps r) (hPs r) hq0 hx
    rw [h', norm_zero] at this; norm_num at this
  have key := sliced_bound_code (setting hq0 hx) (mul_nonneg (by positivity) hq0) i₀
    (fun r => isGood hF (Ps r) (hPs r) hq0 hx) (fun r i hi => killed (Ps r) hq0 i hi)
    (fun r => badBound (z := z) hF hW h hW' (Ps r) (hPs r) hq0 hx)
    (ψ := msect W (magic W i₀) 0) (fun i hi => msect_magic_ne hW hi) M
  have hn : ‖sect F (rounds z U Ps M (magic W i₀)) 0‖ =
      ‖msect W (rounds z U Ps M (magic W i₀)) 0‖ :=
    (norm_rot F (by rw [conjTranspose_conjTranspose, hW']) _).symm
  rw [hn, msect_rounds hF hd hW hP h hW' Ps h0, msect_magic, qv_smul', Pi.smul_apply,
    Pi.smul_apply, norm_smul, norm_smul]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = _ := by ring

end CheckInstance
