/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.KrausCloseness
import FTQCLean.FT.Tower.Coherent.Clifford.Local
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Instruments within `ε` in diamond norm have close Kraus operators (eqs. (15.31), (15.33))

Gottesman's independent noise (Section 15.8.2) attaches to every location a quantum operation
within `ε` of the ideal one in diamond norm (eq. (15.31)) and purifies it (eq. (15.33)).
`StinespringContinuity.exists_kraus_close` does this for a unitary location. The locations of a
circuit also prepare and measure: their ideal operation is an instrument with a recorded outcome,
`X ↦ ∑_b J_b X J_bᴴ ⊗ |b⟩⟨b|`. This file treats every instrument with finitely many outcomes, with
Kraus operators that are functions of the channel, and transports matrices on the qubits of a
location to the whole register.

## Main definitions

* `DiamondKraus.instrFamily`: the channel of an instrument with a recorded outcome.
* `DiamondKraus.instrKraus`: the Kraus operators, with the recorded outcome, of a channel into
  system and record, read from its Choi-Stinespring isometry.
* `DiamondKraus.instrAmp`: the amplitudes of the Choi-Stinespring purification of an ideal
  instrument.
* `DiamondKraus.AmpClose`: a noisy location within the amplitude `q` of the ideal one, eq. (15.33).
* `DiamondKraus.liftLoc`, `DiamondKraus.restrLoc`: a matrix on the qubits of `S` as a matrix on
  the register, and back; `DiamondKraus.locLabel`: a label of the register read on `S`.

## Main statements

* `DiamondKraus.exists_eq_smul_of_sum_conj_eq`: the Kraus operators of `X ↦ K X Kᴴ` are
  multiples of `K`.
* `DiamondKraus.instrKraus_spec`, `DiamondKraus.sum_instrKraus_conj`,
  `DiamondKraus.sum_norm_instrAmp`, `DiamondKraus.instrKraus_close` (**eq. (15.33) in Kraus
  form for an instrument**): `∑_{e, b} (M_{e b} - c_{e b} J_b)ᴴ (M_{e b} - c_{e b} J_b) ≤ d ε`.
* `DiamondKraus.ampClose_choiKraus`, `DiamondKraus.ampClose_instrFamily_mul`: closeness in diamond
  norm, or a coherent error such as an over-rotation, gives closeness in amplitude.
* `DiamondKraus.liftLoc_mul`, `DiamondKraus.posSemidef_liftLoc`,
  `DiamondKraus.liftLoc_restrLoc`: the transport to the register.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31) and (15.33).
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace DiamondKraus

open StinespringContinuity

/-! ### Kraus operators of a channel with one Kraus operator -/

section RankOne

variable {k : Type} [Fintype k] [DecidableEq k]

/-- `∑_e |x_e|² = ∑_e x_e x̄_e`, as complex numbers. -/
theorem ofReal_sum_norm_sq {E : Type} [Fintype E] (x : E → ℂ) :
    ((∑ e, ‖x e‖ ^ 2 : ℝ) : ℂ) = ∑ e, x e * star (x e) := by
  push_cast
  exact sum_congr rfl fun e _ => (Complex.mul_conj' (x e)).symm

/-- A family of complex numbers with `∑_e x_e x̄_e = 0` vanishes. -/
theorem eq_zero_of_sum_mul_star_eq_zero {E : Type} [Fintype E] {x : E → ℂ}
    (h : ∑ e, x e * star (x e) = 0) (e : E) : x e = 0 := by
  have h' : ∑ e, ‖x e‖ ^ 2 = 0 := Complex.ofReal_injective (by
    rw [← Matrix.star_dotProduct_self_eq_sum, dotProduct_comm]
    exact h.trans Complex.ofReal_zero.symm)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp h' e (mem_univ e)))

omit [DecidableEq k] in
/-- **The Kraus operators of `X ↦ K X Kᴴ` are multiples of `K`**: if `∑_e A_e X A_eᴴ = K X Kᴴ`
for every `X`, then `A_e = c_e K` with `∑_e |c_e|² = 1`. (For `K = 0` every `A_e` vanishes and
any unit vector `c` will do; the index type is nonempty.) -/
theorem exists_eq_smul_of_sum_conj_eq {E : Type} [Fintype E] [Nonempty E]
    {A : E → Matrix k k ℂ} {K : Matrix k k ℂ} (h : ∀ X, ∑ e, A e * X * (A e)ᴴ = K * X * Kᴴ) :
    ∃ c : E → ℂ, (∀ e, A e = c e • K) ∧ ∑ e, ‖c e‖ ^ 2 = 1 := by
  classical
  have hent : ∀ i j a b, ∑ e, A e a i * star (A e b j) = K a i * star (K b j) := by
    intro i j a b
    rw [← mul_single_mul_conjTranspose_apply, ← h (Matrix.single i j 1), Matrix.sum_apply]
    exact sum_congr rfl fun e _ => (mul_single_mul_conjTranspose_apply _ _ _ _ _).symm
  by_cases hK : K = 0
  · subst hK
    have hA : ∀ e, A e = 0 := fun e => by
      ext a i
      rw [Matrix.zero_apply]
      exact eq_zero_of_sum_mul_star_eq_zero (x := fun e => A e a i)
        (by rw [hent i i a a]; simp) e
    obtain ⟨e₀⟩ := ‹Nonempty E›
    refine ⟨fun e => if e = e₀ then 1 else 0, fun e => by rw [hA e, smul_zero], ?_⟩
    rw [sum_eq_single e₀ (fun e _ he => by simp [he]) (by simp)]
    simp
  obtain ⟨p, q, hκ⟩ : ∃ p q, K p q ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hK (Matrix.ext hc)
  have hκ' : star (K p q) ≠ 0 := star_ne_zero.mpr hκ
  set c : E → ℂ := fun e => A e p q * (K p q)⁻¹ with hc
  have hcc : ∑ e, c e * star (c e) = 1 := by
    have : ∀ e, c e * star (c e) =
        A e p q * star (A e p q) * ((K p q)⁻¹ * star (K p q)⁻¹) := fun e => by
      simp only [hc, star_mul']
      ring
    rw [sum_congr rfl fun e _ => this e, ← sum_mul, hent q q p p, star_inv₀]
    field_simp
  have hcA : ∀ a i, ∑ e, A e a i * star (c e) = K a i := by
    intro a i
    have : ∀ e, A e a i * star (c e) = A e a i * star (A e p q) * star (K p q)⁻¹ := fun e => by
      simp only [hc, star_mul']
      ring
    rw [sum_congr rfl fun e _ => this e, ← sum_mul, hent i q a p, star_inv₀]
    field_simp
  have hcA' : ∀ a i, ∑ e, c e * star (A e a i) = star (K a i) := by
    intro a i
    have : ∀ e, c e * star (A e a i) = A e p q * star (A e a i) * (K p q)⁻¹ := fun e => by
      simp only [hc]
      ring
    rw [sum_congr rfl fun e _ => this e, ← sum_mul, hent q i p a]
    field_simp
  have key : ∀ a i, ∑ e, (A e a i - c e * K a i) * star (A e a i - c e * K a i) = 0 := by
    intro a i
    have hexp : ∀ e, (A e a i - c e * K a i) * star (A e a i - c e * K a i) =
        A e a i * star (A e a i) - A e a i * star (c e) * star (K a i) -
          c e * star (A e a i) * K a i + c e * star (c e) * (K a i * star (K a i)) := fun e => by
      simp only [star_sub, star_mul']
      ring
    rw [sum_congr rfl fun e _ => hexp e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← sum_mul, ← sum_mul, ← sum_mul, hent i i a a, hcA a i, hcA' a i, hcc]
    ring
  refine ⟨c, fun e => ?_, ?_⟩
  · ext a i
    rw [Matrix.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mp (eq_zero_of_sum_mul_star_eq_zero (x := fun e => A e a i - c e * K a i)
      (key a i) e)
  · exact Complex.ofReal_injective (by
      rw [← Matrix.star_dotProduct_self_eq_sum, dotProduct_comm]
      exact hcc.trans Complex.ofReal_one.symm)

end RankOne

/-! ### Instruments with a recorded outcome -/

section Instr

variable {k O : Type} [Fintype k] [DecidableEq k] [Fintype O] [DecidableEq O]

/-- **The channel of an instrument with a recorded outcome**: `X ↦ ∑_b J_b X J_bᴴ ⊗ |b⟩⟨b|`, from
the system to the system and the record. -/
def instrFamily (J : O → Matrix k k ℂ) : KrausFamily k (k × O) where
  Index := O
  op b := Matrix.of fun (y : k × O) (a : k) => if y.2 = b then J b y.1 a else 0

/-- The channel of an instrument is trace preserving. -/
theorem instrFamily_isTP {J : O → Matrix k k ℂ} (hJ : ∑ b, (J b)ᴴ * J b = 1) :
    (instrFamily J).IsTP := by
  refine Eq.trans (sum_congr rfl fun (b : O) _ => ?_) hJ
  ext x x'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  have h : ∀ o : O, star ((instrFamily J).op b (y, o) x) * (instrFamily J).op b (y, o) x' =
      if o = b then star (J b y x) * J b y x' else 0 := by
    intro o
    change star (if o = b then J b y x else 0) * (if o = b then J b y x' else 0) = _
    split_ifs
    · rfl
    · exact mul_zero _
  exact (sum_congr rfl fun o _ => h o).trans
    ((sum_ite_eq' univ b fun _ => _).trans (ite_eq_left (mem_univ b)))

/-- **The Kraus operators of a channel into system and record**, with the recorded outcome `b`:
the rows of record `b` of the columns of its Choi-Stinespring isometry
(`StinespringContinuity.stinespring`), indexed by the environment `(k × O) × k`. -/
noncomputable def instrKraus (T : KrausFamily k (k × O)) (e : (k × O) × k) (b : O) :
    Matrix k k ℂ :=
  Matrix.of fun y a => stinespring T ((y, b), e) a

open scoped Classical in
/-- **The amplitudes of the Choi-Stinespring purification of an ideal instrument**: the rows of
record `b` of the columns of the Choi-Stinespring isometry of `instrFamily J` are
`instrAmp J e b • J b` (`DiamondKraus.instrKraus_instrFamily`). -/
noncomputable def instrAmp (J : O → Matrix k k ℂ) : (k × O) × k → O → ℂ :=
  if h : ∃ c : (k × O) × k → O → ℂ, (∀ b, ∑ e, ‖c e b‖ ^ 2 = 1) ∧
      ∀ e b, instrKraus (instrFamily J) e b = c e b • J b then h.choose else fun _ _ => 0

omit [DecidableEq O] in
/-- **The Kraus operators represent the channel**: the block of records `b`, `b'` of the output
is `∑_e M_{e b} X M_{e b'}ᴴ`. -/
theorem instrKraus_spec (T : KrausFamily k (k × O)) (X : Matrix k k ℂ) (y y' : k)
    (b b' : O) :
    T.map X (y, b) (y', b') = ∑ e, (instrKraus T e b * X * (instrKraus T e b')ᴴ) y y' := by
  rw [map_eq_sum_stinespring]
  rfl

omit [DecidableEq k] [DecidableEq O] in
/-- **The Gram matrix of a matrix with rows `((y, b), e)`** is the sum over `e` and `b` of the
Gram matrices of its blocks `y ↦ W ((y, b), e)`. -/
theorem sum_blocks_conj (W : Matrix ((k × O) × ((k × O) × k)) k ℂ) :
    ∑ e, ∑ b, (Matrix.of fun y a => W ((y, b), e) a)ᴴ * (Matrix.of fun y a => W ((y, b), e) a) =
      Wᴴ * W := by
  ext a a'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun e _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [DecidableEq O] in
/-- **The Kraus operators of a trace-preserving channel form an instrument.** -/
theorem sum_instrKraus_conj {T : KrausFamily k (k × O)} (hT : T.IsTP) :
    ∑ e, ∑ b, (instrKraus T e b)ᴴ * instrKraus T e b = 1 := by
  classical
  exact (sum_blocks_conj (stinespring T)).trans (stinespring_isometry hT)

omit [DecidableEq k] in
/-- The diagonal blocks of the channel of an instrument: `X ↦ J_b X J_bᴴ`. -/
theorem instrFamily_map_apply (J : O → Matrix k k ℂ) (X : Matrix k k ℂ) (y y' : k)
    (b : O) : (instrFamily J).map X (y, b) (y', b) = (J b * X * (J b)ᴴ) y y' := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change ∑ b' : O, _ = _
  rw [sum_eq_single b (fun b' _ hb => ?_) (by simp)]
  · simp [instrFamily, Matrix.mul_apply, conjTranspose_apply]
  · simp [instrFamily, Matrix.mul_apply, conjTranspose_apply, Ne.symm hb]

/-- **The Choi-Stinespring purification of an ideal instrument**: its Kraus operators with the
record `b` are multiples of `J b`, with amplitudes of unit norm for every `b`. -/
theorem instrKraus_instrFamily [Nonempty k] (J : O → Matrix k k ℂ) :
    (∀ b, ∑ e, ‖instrAmp J e b‖ ^ 2 = 1) ∧
      ∀ e b, instrKraus (instrFamily J) e b = instrAmp J e b • J b := by
  have hex : ∃ c : (k × O) × k → O → ℂ, (∀ b, ∑ e, ‖c e b‖ ^ 2 = 1) ∧
      ∀ e b, instrKraus (instrFamily J) e b = c e b • J b := by
    have h : ∀ b, ∃ c : (k × O) × k → ℂ,
        (∀ e, instrKraus (instrFamily J) e b = c e • J b) ∧ ∑ e, ‖c e‖ ^ 2 = 1 := fun b =>
      have : Nonempty O := ⟨b⟩
      exists_eq_smul_of_sum_conj_eq fun X => by
        ext y y'
        rw [Matrix.sum_apply, ← instrKraus_spec, instrFamily_map_apply]
    choose c hc hn using h
    exact ⟨fun e b => c b e, hn, fun e b => hc b e⟩
  rw [instrAmp, dite_eq_left hex]
  exact hex.choose_spec

/-- The amplitudes of the purification of an ideal instrument have unit norm, for every
outcome. -/
theorem sum_norm_instrAmp [Nonempty k] (J : O → Matrix k k ℂ) (b : O) :
    ∑ e, ‖instrAmp J e b‖ ^ 2 = 1 :=
  (instrKraus_instrFamily J).1 b

/-- **Eq. (15.33) in Kraus form for an instrument**: if the channel `T` of a noisy location on a
`d`-dimensional system, with its recorded outcome, is within `ε` in diamond norm (eq. (15.31)) of
the ideal instrument `J`, then its Kraus operators `M_{e b}` satisfy
`∑_{e, b} (M_{e b} - c_{e b} J_b)ᴴ (M_{e b} - c_{e b} J_b) ≤ d ε`, with the amplitudes
`c = instrAmp J` of a purification of the ideal instrument. -/
theorem instrKraus_close [Nonempty k] (T : KrausFamily k (k × O)) (J : O → Matrix k k ℂ)
    {ε : ℝ} (hε : IndependentNoise.diamondNorm (T.map - (instrFamily J).map) ≤ ε) :
    (((Fintype.card k * ε : ℝ) : ℂ) • (1 : Matrix k k ℂ) -
      ∑ e, ∑ b, (instrKraus T e b - instrAmp J e b • J b)ᴴ *
        (instrKraus T e b - instrAmp J e b • J b)).PosSemidef := by
  have hsum : ∑ e, ∑ b, (instrKraus T e b - instrAmp J e b • J b)ᴴ *
      (instrKraus T e b - instrAmp J e b • J b) =
      (stinespring T - stinespring (instrFamily J))ᴴ *
        (stinespring T - stinespring (instrFamily J)) := by
    rw [← sum_blocks_conj]
    refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => ?_
    rw [← (instrKraus_instrFamily J).2 e b]
    rfl
  rw [hsum]
  exact posSemidef_smul_one_sub_conjTranspose_mul_self _
    ((norm_stinespring_sub_sq_le T (instrFamily J)).trans
      (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)))

/-! ### Closeness of an instrument to an ideal one, in amplitude -/

omit [DecidableEq k] [DecidableEq O] [Fintype O] [Fintype k] in
/-- **The Kraus operators with the recorded outcome `o`** of a channel into system and record. -/
def outcomeOp (T : KrausFamily k (k × O)) (a : T.Index) (o : O) : Matrix k k ℂ :=
  Matrix.of fun y x => T.op a (y, o) x

omit [DecidableEq O] in
/-- The Kraus operators of a trace-preserving channel, sorted by the recorded outcome, are an
instrument. -/
theorem sum_outcomeOp_conj {T : KrausFamily k (k × O)} (hT : T.IsTP) :
    ∑ a, ∑ o, (outcomeOp T a o)ᴴ * outcomeOp T a o = 1 := by
  refine Eq.trans (sum_congr rfl fun a _ => ?_) hT
  ext x x'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, outcomeOp, of_apply]
  rw [Fintype.sum_prod_type, sum_comm]

omit [DecidableEq k] [Fintype O] [DecidableEq O] in
/-- The diagonal blocks of the output of a channel into system and record. -/
theorem map_apply_diag (T : KrausFamily k (k × O)) (X : Matrix k k ℂ) (y y' : k) (o : O) :
    T.map X (y, o) (y', o) = (∑ a, outcomeOp T a o * X * (outcomeOp T a o)ᴴ) y y' := by
  rw [KrausFamily.map_apply, Matrix.sum_apply, Matrix.sum_apply]
  rfl

omit [DecidableEq O] in
/-- **A noisy location within the amplitude `q` of the ideal one** (Gottesman, eq. (15.33), in Kraus
form): the channel `T` has Kraus operators `M_{a o}` with the recorded outcome `o` and there are
amplitudes `c` with `∑_{a, o} (M_{a o} - c_{a o} J_o)ᴴ (M_{a o} - c_{a o} J_o) ≤ q ^ 2`, so that the
purifications of `T` and of the ideal instrument `J` differ by at most `q` in operator norm. -/
def AmpClose (T : KrausFamily k (k × O)) (J : O → Matrix k k ℂ) (q : ℝ) : Prop :=
  ∃ c : T.Index → O → ℂ, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix k k ℂ) -
    ∑ a, ∑ o, (outcomeOp T a o - c a o • J o)ᴴ * (outcomeOp T a o - c a o • J o)).PosSemidef

/-- The channel `T` in the Kraus representation read from its Choi-Stinespring isometry. -/
noncomputable def choiKraus (T : KrausFamily k (k × O)) : KrausFamily k (k × O) where
  Index := (k × O) × k
  op e := Matrix.of fun y x => instrKraus T e y.2 y.1 x

omit [DecidableEq O] in
theorem choiKraus_isTP {T : KrausFamily k (k × O)} (hT : T.IsTP) : (choiKraus T).IsTP := by
  refine Eq.trans (sum_congr rfl fun e _ => ?_) (sum_instrKraus_conj hT)
  ext x x'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [sum_comm, Fintype.sum_prod_type]
  rfl

omit [DecidableEq O] in
/-- The two representations have the same diagonal blocks. -/
theorem sum_outcomeOp_choiKraus (T : KrausFamily k (k × O)) (X : Matrix k k ℂ) (o : O) :
    ∑ e, outcomeOp (choiKraus T) e o * X * (outcomeOp (choiKraus T) e o)ᴴ =
      ∑ a, outcomeOp T a o * X * (outcomeOp T a o)ᴴ := by
  ext y y'
  rw [← map_apply_diag T, instrKraus_spec, Matrix.sum_apply]
  rfl

/-- **Eq. (15.31) gives eq. (15.33)**: a channel within `ε` of the ideal instrument in diamond norm,
on a system of dimension `d`, is within the amplitude `q` of it if `d ε ≤ q ^ 2`. -/
theorem ampClose_choiKraus [Nonempty k] {T : KrausFamily k (k × O)} {J : O → Matrix k k ℂ}
    {ε q : ℝ} (hε : IndependentNoise.diamondNorm (T.map - (instrFamily J).map) ≤ ε)
    (hq : Fintype.card k * ε ≤ q ^ 2) : AmpClose (choiKraus T) J q := by
  refine ⟨instrAmp J, ?_⟩
  have h2 : (((q ^ 2 - Fintype.card k * ε : ℝ) : ℂ) • (1 : Matrix k k ℂ)).PosSemidef :=
    PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hq)
  have h3 := (instrKraus_close T J hε).add h2
  refine (congrArg PosSemidef ?_).mpr h3
  have e : ((q ^ 2 : ℝ) : ℂ) • (1 : Matrix k k ℂ) = ((Fintype.card k * ε : ℝ) : ℂ) • 1 +
      ((q ^ 2 - Fintype.card k * ε : ℝ) : ℂ) • 1 := by
    rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel]
  rw [e, add_sub_right_comm]
  rfl

/-- **A coherent error before the ideal location** (Gottesman, eqs. (15.32), (15.33)): the
instrument `X ↦ ∑_o J_o E X Eᴴ J_oᴴ ⊗ |o⟩⟨o|`, `E` within `q` of the identity in operator norm, is
within the amplitude `q` of the ideal instrument `J`. -/
theorem ampClose_instrFamily_mul {J : O → Matrix k k ℂ} (hJ : ∑ o, (J o)ᴴ * J o = 1)
    (E : Matrix k k ℂ) {q : ℝ} (hE : ‖E - 1‖ ≤ q) :
    AmpClose (instrFamily fun o => J o * E) J q := by
  have hE2 : ‖E - 1‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
  refine ⟨fun (a : O) o => if o = a then 1 else 0, ?_⟩
  refine (congrArg PosSemidef ?_).mpr
    (posSemidef_smul_one_sub_conjTranspose_mul_self (E - 1) hE2)
  congr 1
  let T : KrausFamily k (k × O) := instrFamily fun o => J o * E
  have h1 : ∀ a o : O, outcomeOp T a o -
      (if o = a then (1 : ℂ) else 0) • J o = if o = a then J a * (E - 1) else 0 := by
    intro a o
    split_ifs with h
    · subst h
      rw [one_smul, Matrix.mul_sub, Matrix.mul_one]
      congr 1
      ext y x
      exact ite_eq_left rfl
    · rw [zero_smul, sub_zero]
      ext y x
      exact ite_eq_right h
  calc ∑ a : O, ∑ o, (outcomeOp T a o - (if o = a then (1 : ℂ) else 0) • J o)ᴴ *
        (outcomeOp T a o - (if o = a then (1 : ℂ) else 0) • J o)
      = ∑ a, (J a * (E - 1))ᴴ * (J a * (E - 1)) := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_eq_single a (fun o _ ho => by rw [h1, ite_eq_right ho, Matrix.mul_zero]) (by simp),
          h1, ite_eq_left rfl]
    _ = (E - 1)ᴴ * (∑ a, (J a)ᴴ * J a) * (E - 1) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact sum_congr rfl fun a _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (E - 1)ᴴ * (E - 1) := by rw [hJ, Matrix.mul_one]

end Instr

/-! ### Matrices on the qubits of a location, on the register -/

section Lift

variable {Q : Type} [Fintype Q] [DecidableEq Q] (S : Finset Q)

/-- A configuration of the register from a configuration of `S` and one of the other qubits. -/
def glue (a : S → F2) (x : Q → F2) : Q → F2 := fun q => if h : q ∈ S then a ⟨q, h⟩ else x q

/-- **A matrix on the qubits of `S` as a matrix on the register**: it acts on the qubits of `S`
and as the identity on the others. -/
def liftLoc (M : Matrix (S → F2) (S → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun x y => if ∀ q, q ∉ S → x q = y q then M (fun s => x s) (fun s => y s) else 0

/-- **The matrix on the qubits of `S` of a matrix on the register**: its block at the other
qubits in `0`. -/
def restrLoc (K : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (S → F2) (S → F2) ℂ :=
  Matrix.of fun a b => K (glue S a 0) (glue S b 0)

/-- **A label of the register read on `S`**: a pair of configurations of the register with a
bit, vanishing outside `S`, is a label of the environment of a location on `S`. -/
def locLabel (e : ((Q → F2) × Bool) × (Q → F2)) : Option (((S → F2) × Bool) × (S → F2)) :=
  if ∀ q, q ∉ S → e.1.1 q = 0 ∧ e.2 q = 0 then some ((fun s => e.1.1 s, e.1.2), fun s => e.2 s)
  else none

variable {S}

omit [Fintype Q] in
/-- The glued configuration reads `a` on `S`. -/
theorem glue_apply_coe (a : S → F2) (x : Q → F2) (s : S) : glue S a x s = a s := by
  rw [glue, dite_eq_left s.property]

omit [Fintype Q] in
/-- The glued configuration reads `x` off `S`. -/
theorem glue_apply_of_notMem (a : S → F2) (x : Q → F2) {q : Q} (hq : q ∉ S) :
    glue S a x q = x q := by
  rw [glue, dite_eq_right hq]

omit [Fintype Q] in
/-- Reading a glued configuration on `S` recovers the configuration of `S`. -/
theorem restrict_glue (a : S → F2) (x : Q → F2) : (fun s : S => glue S a x s) = a :=
  funext (glue_apply_coe a x)

omit [Fintype Q] in
/-- A configuration agreeing with `x` off `S` is glued from its part on `S` and `x`. -/
theorem glue_restrict {w x : Q → F2} (h : ∀ q, q ∉ S → w q = x q) :
    glue S (fun s : S => w s) x = w := by
  funext q
  by_cases hq : q ∈ S
  · exact glue_apply_coe _ x ⟨q, hq⟩
  · rw [glue_apply_of_notMem _ x hq, h q hq]

/-- **Sums over the configurations agreeing with `x` off `S`** are sums over the configurations
of `S`. -/
theorem sum_ite_agree {M : Type*} [AddCommMonoid M] (x : Q → F2) (f : (Q → F2) → M) :
    ∑ w, (if ∀ q, q ∉ S → w q = x q then f w else 0) = ∑ a : S → F2, f (glue S a x) := by
  rw [← sum_filter]
  refine sum_nbij' (fun w s => w s) (fun a => glue S a x) (fun _ _ => mem_univ _)
    (fun a _ => mem_filter.mpr ⟨mem_univ _, fun q hq => glue_apply_of_notMem a x hq⟩)
    (fun w hw => glue_restrict (mem_filter.mp hw).2) (fun a _ => restrict_glue a x)
    (fun w hw => ?_)
  rw [glue_restrict (mem_filter.mp hw).2]

/-- A lifted matrix acts on the qubits of `S` only. -/
theorem isLocalMat_liftLoc (M : Matrix (S → F2) (S → F2) ℂ) :
    QCoh.IsLocalMat S (liftLoc S M) := by
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y z hz => ?_⟩
  · rw [liftLoc, of_apply, ite_eq_right fun h => hxy (h q hq)]
  · have hc : (∀ q, q ∉ S → (x + z) q = (y + z) q) ↔ ∀ q, q ∉ S → x q = y q :=
      forall_congr' fun q => imp_congr_right fun _ => by rw [Pi.add_apply, Pi.add_apply,
        add_left_inj]
    have hr : ∀ w : Q → F2, (fun s : S => (w + z) s) = fun s : S => w s := fun w =>
      funext fun s => by rw [Pi.add_apply, hz s s.property, add_zero]
    simp only [liftLoc, of_apply, hc, hr]

/-- The lift is multiplicative. -/
theorem liftLoc_mul (M N : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (M * N) = liftLoc S M * liftLoc S N := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ q, q ∉ S → x q = y q
  · have hterm : ∀ w, liftLoc S M x w * liftLoc S N w y =
        if ∀ q, q ∉ S → w q = y q then
          M (fun s => x s) (fun s => w s) * N (fun s => w s) (fun s => y s) else 0 := by
      intro w
      by_cases hw : ∀ q, q ∉ S → w q = y q
      · simp only [liftLoc, of_apply, ite_eq_left hw,
          ite_eq_left fun q hq => (hxy q hq).trans (hw q hq).symm]
      · simp only [liftLoc, of_apply, ite_eq_right hw, mul_zero]
    rw [sum_congr rfl fun w _ => hterm w, sum_ite_agree, liftLoc, of_apply, ite_eq_left hxy,
      Matrix.mul_apply]
    simp only [restrict_glue]
  · rw [liftLoc, of_apply, ite_eq_right hxy]
    refine (sum_eq_zero fun w _ => ?_).symm
    by_cases hw : ∀ q, q ∉ S → w q = y q
    · simp only [liftLoc, of_apply, ite_eq_right fun h : ∀ q, q ∉ S → x q = w q =>
        hxy fun q hq => (h q hq).trans (hw q hq), zero_mul]
    · simp only [liftLoc, of_apply, ite_eq_right hw, mul_zero]

/-- The lift commutes with the adjoint. -/
theorem liftLoc_conjTranspose (M : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S Mᴴ = (liftLoc S M)ᴴ := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, conjTranspose_apply]
  by_cases h : ∀ q, q ∉ S → x q = y q
  · rw [ite_eq_left h, ite_eq_left fun q hq => (h q hq).symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun q hq => (h' q hq).symm, star_zero]

/-- The lift is additive. -/
theorem liftLoc_add (M N : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (M + N) = liftLoc S M + liftLoc S N := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- The lift is homogeneous. -/
theorem liftLoc_smul (c : ℂ) (M : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (c • M) = c • liftLoc S M := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- The lift commutes with differences. -/
theorem liftLoc_sub (M N : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (M - N) = liftLoc S M - liftLoc S N := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- The lift of the zero matrix is zero. -/
theorem liftLoc_zero : liftLoc S (0 : Matrix (S → F2) (S → F2) ℂ) = 0 := by
  ext x y
  simp [liftLoc]

/-- The lift commutes with finite sums. -/
theorem liftLoc_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (∑ i ∈ s, M i) = ∑ i ∈ s, liftLoc S (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftLoc_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, liftLoc_add, ih]

/-- The lift of the identity is the identity. -/
theorem liftLoc_one : liftLoc S (1 : Matrix (S → F2) (S → F2) ℂ) = 1 := by
  ext x y
  simp only [liftLoc, of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    split_ifs with h1 h2
    · refine absurd (funext fun q => ?_) hxy
      by_cases hq : q ∈ S
      · exact congrFun h2 ⟨q, hq⟩
      · exact h1 q hq
    · rfl
    · rfl

/-- The lift of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_liftLoc {M : Matrix (S → F2) (S → F2) ℂ} (hM : M.PosSemidef) :
    (liftLoc S M).PosSemidef := by
  obtain ⟨N, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [star_eq_conjTranspose, liftLoc_mul, liftLoc_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

/-- **A matrix acting on the qubits of `S` is the lift of its block.** -/
theorem liftLoc_restrLoc {K : Matrix (Q → F2) (Q → F2) ℂ} (hK : QCoh.IsLocalMat S K) :
    liftLoc S (restrLoc S K) = K := by
  ext x y
  simp only [liftLoc, restrLoc, of_apply]
  split_ifs with hxy
  · obtain ⟨z, hz, hzx⟩ : ∃ z : Q → F2, (∀ q ∈ S, z q = 0) ∧ ∀ q, q ∉ S → z q = x q :=
      ⟨fun q => if q ∈ S then 0 else x q, fun q hq => ite_eq_left hq,
        fun q hq => ite_eq_right hq⟩
    have hglue : ∀ w : Q → F2, (∀ q, q ∉ S → w q = x q) → glue S (fun s => w s) 0 + z = w :=
      fun w hw => funext fun q => by
        by_cases hq : q ∈ S
        · rw [Pi.add_apply, hz q hq, add_zero, glue_apply_coe _ _ ⟨q, hq⟩]
        · rw [Pi.add_apply, glue_apply_of_notMem _ _ hq, hzx q hq, Pi.zero_apply, zero_add,
            hw q hq]
    rw [← hK.2 _ _ z hz, hglue x fun _ _ => rfl, hglue y fun q hq => (hxy q hq).symm]
  · push Not at hxy
    exact (hK.1 x y hxy).symm

/-- A local label, glued with zeros into a label of the register, reads back on `S`. -/
theorem locLabel_glue (e : ((S → F2) × Bool) × (S → F2)) :
    locLabel S ((glue S e.1.1 0, e.1.2), glue S e.2 0) = some e := by
  rw [locLabel, ite_eq_left fun q hq =>
    ⟨glue_apply_of_notMem _ _ hq, glue_apply_of_notMem _ _ hq⟩]
  simp only [restrict_glue]

/-- **Sums over the labels of the register read on `S`** are sums over the labels of the
environment of a location on `S`. -/
theorem sum_locLabel {M : Type*} [AddCommMonoid M] (f : ((S → F2) × Bool) × (S → F2) → M) :
    ∑ e : ((Q → F2) × Bool) × (Q → F2), (locLabel S e).elim 0 f = ∑ e', f e' := by
  symm
  refine sum_of_injOn (fun e => ((glue S e.1.1 0, e.1.2), glue S e.2 0)) (fun a _ b _ hab => ?_)
    (fun _ _ => mem_coe.mpr (mem_univ _)) (fun i _ hi => ?_) (fun e _ => ?_)
  · exact Option.some_injective _ ((locLabel_glue a).symm.trans
      ((congrArg (locLabel S) hab).trans (locLabel_glue b)))
  · rw [locLabel]
    split_ifs with h
    · refine absurd ⟨((fun s => i.1.1 s, i.1.2), fun s => i.2 s), mem_coe.mpr (mem_univ _), ?_⟩ hi
      dsimp only
      rw [glue_restrict (x := 0) fun q hq => (h q hq).1,
        glue_restrict (x := 0) fun q hq => (h q hq).2]
    · rfl
  · rw [locLabel_glue]
    rfl

end Lift

end DiamondKraus
