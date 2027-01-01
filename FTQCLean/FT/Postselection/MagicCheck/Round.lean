/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MagicCheck.Frame
import FTQCLean.FT.Postselection.GradedContraction

/-!
# A check round of a stabilizer code, expanded over fault configurations

A round of a stabilizer code with a check, in decoded coordinates, as the composite of three
steps:
1. coherent noise on every data qubit, `I + D_i` with `D_i = Σ_{a,b} d_i(a,b) X^a Z^b`;
2. the accepted check `C = (1 + U)/2` (`CheckFrame`);
3. a syndrome round: every generator `g_j` is measured and accepted on `+1`, with accepted
   part `(1 + c_j) Π_j^+ + m_j Π_j^-`. Here `m_j` is the amplitude of a **misreported
   outcome**.

The round is written as its expansion over fault configurations `σ`, as in
`RepetitionRound`. Each data qubit takes the ideal term or one term `d_i(a,b) X^a Z^b`, and
each generator the ideal or the fault term. All of `d, c, m` are at most `q` in modulus.

* `CheckRound.roundDec`: the round on decoded coordinates.
* `CheckRound.sect_roundDec`: the round in sector form is `Σ_σ amp σ • act (blk σ)`. Here the
  block `blk σ w' w` is (syndrome factor) ∘ (check) ∘ `pmap (E σ)`.
* `CheckRound.norm_blk_le`: every block has norm at most the bound on its syndrome factor.
  The check is a projector (`CheckFrame.codeBlock_mul_self`), so it has norm at most `1`.
* `CheckRound.csec_eq_zero`: the check is block-diagonal in the junk weight.
-/

open Finset Matrix GradedCone

namespace CheckRound

open Pauli StabCode StabilizerSectors CheckFrame

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι}

/-! ### A projector has norm at most one -/

omit [Fintype lam] [DecidableEq lam] [DecidableEq κ] in
theorem sum_norm_sq_mulVec_le {n : Type*} [Fintype n] {C : Matrix n n ℂ} (hC : C * C = C)
    (hH : Cᴴ = C) (v : n → ℂ) : ∑ i, ‖(C *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  set y : EuclideanSpace ℂ n := WithLp.toLp 2 (C *ᵥ v)
  have hyy : (inner ℂ y y : ℂ) = inner ℂ x y := by
    simp only [x, y, EuclideanSpace.inner_toLp_toLp]
    rw [star_mulVec, hH, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, hC,
      dotProduct_comm]
  have hle : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    rw [← @inner_self_eq_norm_sq ℂ, hyy]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm x y)
  have hy : ‖y‖ ≤ ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  have := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this

/-! ### Fault configurations -/

/-- The fault parameters of a round. -/
structure Params (ι κ : Type*) where
  /-- The coefficient of `X^a Z^b` in the fault on data qubit `i`. -/
  d : ι → F2 × F2 → ℂ
  /-- The fault term of the syndrome measurement on the accepted outcome. -/
  c : κ → ℂ
  /-- The misreport amplitude. -/
  m : κ → ℂ

/-- All parameters are at most `q` in modulus. -/
def Params.Bounded (P : Params ι κ) (q : ℝ) : Prop :=
  (∀ i ab, ‖P.d i ab‖ ≤ q) ∧ (∀ j, ‖P.c j‖ ≤ q) ∧ (∀ j, ‖P.m j‖ ≤ q)

/-- A fault configuration: a data term for each qubit, a syndrome term for each generator. -/
abbrev Cfg (ι κ : Type*) := (ι → Option (F2 × F2)) × (κ → Fin 2)

/-- The number of faulty locations. -/
def nf (σ : Cfg ι κ) : ℕ := (univ.filter fun i => σ.1 i ≠ none).card +
  (univ.filter fun j => σ.2 j ≠ 0).card

/-- The data Pauli of a configuration. -/
def epauli (σ : Cfg ι κ) : Pauli ι :=
  ⟨fun i => ((σ.1 i).map Prod.fst).getD 0, fun i => ((σ.1 i).map Prod.snd).getD 0, 0⟩

/-- The data amplitude of a configuration. -/
def amp (P : Params ι κ) (σ : Cfg ι κ) : ℂ :=
  ∏ i, match σ.1 i with
    | none => 1
    | some ab => P.d i ab

/-- The syndrome factor of a configuration at the syndrome `s`. -/
def chi (P : Params ι κ) (σ : Cfg ι κ) (s : κ → F2) : ℂ :=
  ∏ j, if σ.2 j = 0 then (if s j = 0 then 1 else 0) else (if s j = 0 then P.c j else P.m j)

/-! ### The round on decoded coordinates -/

variable (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (U : Matrix (ι → F2) (ι → F2) ℂ)

/-- **The round on decoded coordinates**: noise, then the check, then the syndrome round. -/
noncomputable def roundDec (P : Params ι κ) (v : (lam → F2) × (κ → F2) → ℂ) :
    (lam → F2) × (κ → F2) → ℂ :=
  fun p => ∑ σ : Cfg ι κ, amp P σ * (chi P σ p.2 *
    (checkDec F z U *ᵥ (F.decodedMatrix (epauli σ) *ᵥ v)) p)

/-! ### The blocks -/

/-- The check from weight `w` to weight `w'`. -/
noncomputable def csec (w' w : Wt ι) : Fs F w →L[ℂ] Fs F w' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 fun x' => WithLp.toLp 2 fun s' =>
        ∑ x, ∑ s : Sec F w, checkDec F z U (x', s'.val) (x, s.val) * X x s
      map_add' := fun X Y => by
        ext x' s'; simp only [PiLp.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c X => by
        ext x' s'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring }

/-- The syndrome factor on weight `w`. -/
noncomputable def xsec (χ : (κ → F2) → ℂ) (w : Wt ι) : Fs F w →L[ℂ] Fs F w :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 fun x' => WithLp.toLp 2 fun s' => χ s'.val * X x' s'
      map_add' := fun X Y => by ext x' s'; simp only [PiLp.add_apply]; ring
      map_smul' := fun c X => by
        ext x' s'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

/-- **The block of a configuration**: syndrome factor, check, data Pauli. -/
noncomputable def blk (P : Params ι κ) (σ : Cfg ι κ) (w' w : Wt ι) : Fs F w →L[ℂ] Fs F w' :=
  (xsec F (chi P σ) w').comp ((csec F z U w' w').comp (pmap F (fun _ => 1) (epauli σ) w' w))

variable {F z U}

omit [DecidableEq ι] [DecidableEq lam] in
theorem sum_sectors {M : Type*} [AddCommMonoid M] (g : (κ → F2) → M) :
    ∑ w : Wt ι, ∑ s : Sec F w, g s.val = ∑ s, g s := by
  rw [← Finset.sum_fiberwise univ (wsec F) g]
  refine sum_congr rfl fun w _ => ?_
  exact (Finset.sum_subtype (univ.filter fun t => wsec F t = w) (p := fun t => jw F t = w.val)
    (fun t => by simp [wsec, Fin.ext_iff]) g).symm

variable (F z)

/-- A sector vector as a decoded vector. -/
def ofSec {w : Wt ι} (X : Fs F w) : (lam → F2) × (κ → F2) → ℂ :=
  fun p => if hp : jw F p.2 = w.val then X p.1 ⟨p.2, hp⟩ else 0

omit [DecidableEq ι] in
theorem norm_sq_ofSec {w : Wt ι} (X : Fs F w) : ‖X‖ ^ 2 = ∑ p, ‖ofSec F X p‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  have := sum_sec F w (fun t => ‖ofSec F X (x, t)‖ ^ 2)
  rw [← add_zero (∑ s : Sec F w, ‖X x s‖ ^ 2)]
  calc _ = ∑ t : Sec F w, ‖ofSec F X (x, t.val)‖ ^ 2 + 0 := by
        congr 1; exact sum_congr rfl fun t _ => by simp [ofSec, t.property]
    _ = _ := by
        rw [add_zero, this]
        exact sum_congr rfl fun t _ => by
          split_ifs with ht
          · rfl
          · simp [ofSec, ht]

omit [DecidableEq ι] [DecidableEq lam] in
theorem sum_sec_gen {M : Type*} [AddCommMonoid M] (w : Wt ι) (g : (κ → F2) → M) :
    ∑ s : Sec F w, g s.val = ∑ t, if jw F t = w.val then g t else 0 := by
  rw [← sum_filter, ← Finset.sum_subtype (univ.filter fun t => jw F t = w.val) (by simp)]

theorem csec_apply {w' w : Wt ι} (X : Fs F w) (x' : lam → F2) (s' : Sec F w') :
    csec F z U w' w X x' s' = (checkDec F z U *ᵥ ofSec F X) (x', s'.val) := by
  simp only [csec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have hX : ∀ t : Sec F w, X x t = ofSec F X (x, t.val) := fun t => by
    simp only [ofSec, t.property, dite_true]
  calc _ = ∑ t : Sec F w, checkDec F z U (x', s'.val) (x, t.val) * ofSec F X (x, t.val) :=
        sum_congr rfl fun t _ => by rw [hX]
    _ = _ := by
        rw [sum_sec_gen F w (fun t => checkDec F z U (x', s'.val) (x, t) * ofSec F X (x, t))]
        exact sum_congr rfl fun t _ => by
          split_ifs with ht
          · rfl
          · simp [ofSec, ht]

variable (h : CliffordCheck S U)

include h in
/-- **The check has norm at most `1`** on every block. -/
theorem norm_csec_le (w' w : Wt ι) : ‖csec F z U w' w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [one_mul, norm_sq_ofSec F X, PiLp.norm_sq_eq_of_L2]
  have hC := sum_norm_sq_mulVec_le (checkDec_mul_self F h z) (checkDec_conjTranspose F h z)
    (ofSec F X)
  refine le_trans ?_ hC
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x' _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hs := sum_sec F w' (fun t => ‖(checkDec F z U *ᵥ ofSec F X) (x', t)‖ ^ 2)
  calc ∑ s' : Sec F w', ‖csec F z U w' w X x' s'‖ ^ 2
      = ∑ s' : Sec F w', ‖(checkDec F z U *ᵥ ofSec F X) (x', s'.val)‖ ^ 2 :=
        sum_congr rfl fun s' _ => by rw [csec_apply]
    _ = _ := hs
    _ ≤ _ := sum_le_sum fun t _ => by split_ifs <;> first | exact le_rfl | positivity

include h in
/-- **The check is block-diagonal in the junk weight.** -/
theorem csec_eq_zero (hF : F.IsMinWeight) {w' w : Wt ι} (hw : w' ≠ w) : csec F z U w' w = 0 := by
  ext X x' s'
  rw [csec_apply]
  simp only [zero_apply, PiLp.zero_apply, mulVec, dotProduct]
  refine sum_eq_zero fun p _ => ?_
  by_cases hp : jw F p.2 = w.val
  · have : checkDec F z U (x', s'.val) p = 0 := by
      by_contra hne
      have := jw_eq_of_checkDec_ne_zero F h z hF (x := p.1) (s := p.2) hne
      exact hw (Fin.ext (by rw [← s'.property, this, hp]))
    rw [this, zero_mul]
  · simp [ofSec, hp]

include h in
/-- **The check on sectors** is the decoded check. -/
theorem csec_sect (hF : F.IsMinWeight) (u : (lam → F2) × (κ → F2) → ℂ) (w : Wt ι) :
    csec F z U w w (sect F u w) = sect F (checkDec F z U *ᵥ u) w := by
  ext x' s'
  rw [csec_apply]
  simp only [sect, PiLp.toLp_apply, mulVec, dotProduct]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : jw F p.2 = w.val
  · simp [ofSec, hp]
  · have : checkDec F z U (x', s'.val) p = 0 := by
      by_contra hne
      exact hp ((jw_eq_of_checkDec_ne_zero F h z hF (x := p.1) (s := p.2) hne).symm.trans
        s'.property)
    rw [this, zero_mul, zero_mul]

omit [DecidableEq ι] in
theorem norm_xsec_le (χ : (κ → F2) → ℂ) (w : Wt ι) {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ s, ‖χ s‖ ≤ M) : ‖xsec F χ w‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun X => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp only [xsec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hχ _) 2) (by positivity)

include h in
/-- **The block of a configuration** acts on sectors as the configuration's term acts on decoded
coordinates. -/
theorem act_blk (hF : F.IsMinWeight) (P : Params ι κ) (σ : Cfg ι κ)
    (v : (lam → F2) × (κ → F2) → ℂ) :
    act (blk F z U P σ) (sect F v) = sect F (fun p => chi P σ p.2 *
      (checkDec F z U *ᵥ (F.decodedMatrix (epauli σ) *ᵥ v)) p) := by
  funext w'
  have h1 : act (blk F z U P σ) (sect F v) w' = xsec F (chi P σ) w' (csec F z U w' w'
      (act (pmap F (fun _ => 1) (epauli σ)) (sect F v) w')) := by
    simp only [act, blk, ContinuousLinearMap.comp_apply, map_sum]
  rw [h1, act_pmap]
  have h2 : (fun p => (1 : ℂ) * (F.decodedMatrix (epauli σ) *ᵥ v) p) =
      F.decodedMatrix (epauli σ) *ᵥ v := funext fun p => one_mul _
  rw [h2, csec_sect F z h hF]
  ext x' s'
  rfl

omit [DecidableEq ι] [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- `sect` of a finite sum. -/
theorem sect_sum {T : Type*} (t : Finset T) (f : T → (lam → F2) × (κ → F2) → ℂ) :
    sect F (fun p => ∑ i ∈ t, f i p) = ∑ i ∈ t, sect F (f i) := by
  funext w; ext x s
  simp only [sect, Finset.sum_apply, WithLp.ofLp_sum, PiLp.toLp_apply]

include h in
/-- **The round in sector form.** -/
theorem sect_roundDec (hF : F.IsMinWeight) (P : Params ι κ) (v : (lam → F2) × (κ → F2) → ℂ) :
    sect F (roundDec F z U P v) = ∑ σ : Cfg ι κ, amp P σ • act (blk F z U P σ) (sect F v) := by
  change sect F (fun p => ∑ σ : Cfg ι κ, amp P σ * (chi P σ p.2 *
    (checkDec F z U *ᵥ (F.decodedMatrix (epauli σ) *ᵥ v)) p)) = _
  rw [sect_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [act_blk F z h hF]
  funext w; ext x s
  simp [sect]

include h in
/-- **A block has norm at most the bound on its syndrome factor.** -/
theorem norm_blk_le (P : Params ι κ) (σ : Cfg ι κ) (w' w : Wt ι) {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ s, ‖chi P σ s‖ ≤ M) : ‖blk F z U P σ w' w‖ ≤ M := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_xsec_le F _ w' hM hχ) (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _) hM).trans ?_
  have h1 := norm_csec_le F z h w' w'
  have h2 := norm_pmap_le F (fun _ => (1 : ℂ)) (epauli σ) w' w zero_le_one fun _ => by simp
  have : ‖csec F z U w' w'‖ * ‖pmap F (fun _ => (1 : ℂ)) (epauli σ) w' w‖ ≤ 1 := by
    nlinarith [norm_nonneg (csec F z U w' w'), norm_nonneg (pmap F (fun _ => (1 : ℂ))
      (epauli σ) w' w)]
  nlinarith

end CheckRound
