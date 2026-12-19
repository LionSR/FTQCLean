/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.KrausCloseness
import FTQCLean.FT.Tower.CoherentCliffordLocal

/-!
# Instruments within `ε` in diamond norm have close Kraus operators (eqs. (15.31), (15.33))

Gottesman's independent noise (Section 15.8.2) attaches to every location a quantum operation
within `ε` of the ideal one in diamond norm (eq. (15.31)) and purifies it (eq. (15.33)).
`StinespringContinuity.exists_kraus_close` does this for a unitary location. The locations of a
circuit also prepare and measure: their ideal operation is an instrument with a recorded bit,
`X ↦ ∑_b J_b X J_bᴴ ⊗ |b⟩⟨b|`. This file treats every instrument with two outcomes, with Kraus
operators that are functions of the channel, and transports matrices on the qubits of a
location to the whole register.

## Main definitions

* `DiamondKraus.instrFamily`: the channel of an instrument with a recorded bit.
* `DiamondKraus.instrKraus`: the Kraus operators, with the recorded bit, of a channel into
  system and record, read from its Choi-Stinespring isometry.
* `DiamondKraus.instrAmp`: the amplitudes of the Choi-Stinespring purification of an ideal
  instrument.
* `DiamondKraus.liftLoc`, `DiamondKraus.restrLoc`: a matrix on the qubits of `S` as a matrix on
  the register, and back; `DiamondKraus.locLabel`: a label of the register read on `S`.

## Main statements

* `DiamondKraus.exists_eq_smul_of_sum_conj_eq`: the Kraus operators of `X ↦ K X Kᴴ` are
  multiples of `K`.
* `DiamondKraus.instrKraus_spec`, `DiamondKraus.sum_instrKraus_conj`,
  `DiamondKraus.sum_norm_instrAmp`, `DiamondKraus.instrKraus_close` (**eq. (15.33) in Kraus
  form for an instrument**): `∑_{e, b} (M_{e b} - c_{e b} J_b)ᴴ (M_{e b} - c_{e b} J_b) ≤ d ε`.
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

omit [DecidableEq k] in
-- SKEL unit=g15.lu5_dkraus size=M route=matrix units give a rank-one Gram matrix of the entries
/-- **The Kraus operators of `X ↦ K X Kᴴ` are multiples of `K`**: if `∑_e A_e X A_eᴴ = K X Kᴴ`
for every `X`, then `A_e = c_e K` with `∑_e |c_e|² = 1`. (For `K = 0` every `A_e` vanishes and
any unit vector `c` will do; the index type is nonempty.) -/
theorem exists_eq_smul_of_sum_conj_eq {E : Type} [Fintype E] [Nonempty E]
    {A : E → Matrix k k ℂ} {K : Matrix k k ℂ} (h : ∀ X, ∑ e, A e * X * (A e)ᴴ = K * X * Kᴴ) :
    ∃ c : E → ℂ, (∀ e, A e = c e • K) ∧ ∑ e, ‖c e‖ ^ 2 = 1 := by
  sorry

end RankOne

/-! ### Instruments with a recorded bit -/

section Instr

variable {k : Type} [Fintype k] [DecidableEq k]

/-- **The channel of an instrument with a recorded bit**: `X ↦ ∑_b J_b X J_bᴴ ⊗ |b⟩⟨b|`, from
the system to the system and the record. -/
def instrFamily (J : Bool → Matrix k k ℂ) : KrausFamily k (k × Bool) where
  Index := Bool
  op b := Matrix.of fun (y : k × Bool) (a : k) => if y.2 = b then J b y.1 a else 0

/-- **The Kraus operators of a channel into system and record**, with the recorded bit `b`:
the rows of record `b` of the columns of its Choi-Stinespring isometry
(`StinespringContinuity.stinespring`), indexed by the environment `(k × Bool) × k`. -/
noncomputable def instrKraus (T : KrausFamily k (k × Bool)) (e : (k × Bool) × k) (b : Bool) :
    Matrix k k ℂ :=
  Matrix.of fun y a => stinespring T ((y, b), e) a

open scoped Classical in
/-- **The amplitudes of the Choi-Stinespring purification of an ideal instrument**: the rows of
record `b` of the columns of the Choi-Stinespring isometry of `instrFamily J` are
`instrAmp J e b • J b` (`DiamondKraus.instrKraus_instrFamily`). -/
noncomputable def instrAmp (J : Bool → Matrix k k ℂ) : (k × Bool) × k → Bool → ℂ :=
  if h : ∃ c : (k × Bool) × k → Bool → ℂ, (∀ b, ∑ e, ‖c e b‖ ^ 2 = 1) ∧
      ∀ e b, instrKraus (instrFamily J) e b = c e b • J b then h.choose else fun _ _ => 0

-- SKEL unit=g15.lu5_dkraus size=S route=map_eq_sum_stinespring, entrywise
/-- **The Kraus operators represent the channel**: the block of records `b`, `b'` of the output
is `∑_e M_{e b} X M_{e b'}ᴴ`. -/
theorem instrKraus_spec (T : KrausFamily k (k × Bool)) (X : Matrix k k ℂ) (y y' : k)
    (b b' : Bool) :
    T.map X (y, b) (y', b') = ∑ e, (instrKraus T e b * X * (instrKraus T e b')ᴴ) y y' := by
  sorry

-- SKEL unit=g15.lu5_dkraus size=S route=stinespring_isometry, entrywise
/-- **The Kraus operators of a trace-preserving channel form an instrument.** -/
theorem sum_instrKraus_conj {T : KrausFamily k (k × Bool)} (hT : T.IsTP) :
    ∑ e, ∑ b, (instrKraus T e b)ᴴ * instrKraus T e b = 1 := by
  sorry

-- SKEL unit=g15.lu5_dkraus size=M route=instrKraus_spec at b = b', exists_eq_smul_of_sum_conj_eq
/-- **The Choi-Stinespring purification of an ideal instrument**: its Kraus operators with the
record `b` are multiples of `J b`, with amplitudes of unit norm for every `b`. -/
theorem instrKraus_instrFamily [Nonempty k] (J : Bool → Matrix k k ℂ) :
    (∀ b, ∑ e, ‖instrAmp J e b‖ ^ 2 = 1) ∧
      ∀ e b, instrKraus (instrFamily J) e b = instrAmp J e b • J b := by
  sorry

/-- The amplitudes of the purification of an ideal instrument have unit norm, for every
outcome. -/
theorem sum_norm_instrAmp [Nonempty k] (J : Bool → Matrix k k ℂ) (b : Bool) :
    ∑ e, ‖instrAmp J e b‖ ^ 2 = 1 :=
  (instrKraus_instrFamily J).1 b

-- SKEL unit=g15.lu5_dkraus size=M route=norm_stinespring_sub_sq_le, blocks of (V₁ - V₂)ᴴ (V₁ - V₂)
/-- **Eq. (15.33) in Kraus form for an instrument**: if the channel `T` of a noisy location on a
`d`-dimensional system, with its recorded bit, is within `ε` in diamond norm (eq. (15.31)) of
the ideal instrument `J`, then its Kraus operators `M_{e b}` satisfy
`∑_{e, b} (M_{e b} - c_{e b} J_b)ᴴ (M_{e b} - c_{e b} J_b) ≤ d ε`, with the amplitudes
`c = instrAmp J` of a purification of the ideal instrument. -/
theorem instrKraus_close [Nonempty k] (T : KrausFamily k (k × Bool)) (J : Bool → Matrix k k ℂ)
    {ε : ℝ} (hε : IndependentNoise.diamondNorm (T.map - (instrFamily J).map) ≤ ε) :
    (((Fintype.card k * ε : ℝ) : ℂ) • (1 : Matrix k k ℂ) -
      ∑ e, ∑ b, (instrKraus T e b - instrAmp J e b • J b)ᴴ *
        (instrKraus T e b - instrAmp J e b • J b)).PosSemidef := by
  sorry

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

-- SKEL unit=g15.lu5_dkraus size=S route=unfold; the two clauses of IsLocalMat
/-- A lifted matrix acts on the qubits of `S` only. -/
theorem isLocalMat_liftLoc (M : Matrix (S → F2) (S → F2) ℂ) :
    QCoh.IsLocalMat S (liftLoc S M) := by
  sorry

-- SKEL unit=g15.lu5_dkraus size=M route=sum over the register as a sum over S and the complement
/-- The lift is multiplicative. -/
theorem liftLoc_mul (M N : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (M * N) = liftLoc S M * liftLoc S N := by
  sorry

theorem liftLoc_conjTranspose (M : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S Mᴴ = (liftLoc S M)ᴴ := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, conjTranspose_apply]
  by_cases h : ∀ q, q ∉ S → x q = y q
  · rw [ite_eq_left h, ite_eq_left fun q hq => (h q hq).symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun q hq => (h' q hq).symm, star_zero]

theorem liftLoc_add (M N : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (M + N) = liftLoc S M + liftLoc S N := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem liftLoc_smul (c : ℂ) (M : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (c • M) = c • liftLoc S M := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem liftLoc_sub (M N : Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (M - N) = liftLoc S M - liftLoc S N := by
  ext x y
  simp only [liftLoc, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem liftLoc_zero : liftLoc S (0 : Matrix (S → F2) (S → F2) ℂ) = 0 := by
  ext x y
  simp [liftLoc]

theorem liftLoc_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (S → F2) (S → F2) ℂ) :
    liftLoc S (∑ i ∈ s, M i) = ∑ i ∈ s, liftLoc S (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftLoc_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, liftLoc_add, ih]

-- SKEL unit=g15.lu5_dkraus size=S route=entrywise, a configuration is determined by its two parts
/-- The lift of the identity is the identity. -/
theorem liftLoc_one : liftLoc S (1 : Matrix (S → F2) (S → F2) ℂ) = 1 := by
  sorry

-- SKEL unit=g15.lu5_dkraus size=M route=a positive semidefinite M is Nᴴ N; liftLoc_mul
/-- The lift of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_liftLoc {M : Matrix (S → F2) (S → F2) ℂ} (hM : M.PosSemidef) :
    (liftLoc S M).PosSemidef := by
  sorry

-- SKEL unit=g15.lu5_dkraus size=M route=both clauses of IsLocalMat, translating by the outside part
/-- **A matrix acting on the qubits of `S` is the lift of its block.** -/
theorem liftLoc_restrLoc {K : Matrix (Q → F2) (Q → F2) ℂ} (hK : QCoh.IsLocalMat S K) :
    liftLoc S (restrLoc S K) = K := by
  sorry

-- SKEL unit=g15.lu5_dkraus size=M route=the labels read on S are in bijection with the local labels
/-- **Sums over the labels of the register read on `S`** are sums over the labels of the
environment of a location on `S`. -/
theorem sum_locLabel {M : Type*} [AddCommMonoid M] (f : ((S → F2) × Bool) × (S → F2) → M) :
    ∑ e : ((Q → F2) × Bool) × (Q → F2), (locLabel S e).elim 0 f = ∑ e', f e' := by
  sorry

end Lift

end DiamondKraus
