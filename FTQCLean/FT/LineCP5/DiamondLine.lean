/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.DiamondKraus
import FTQCLean.FT.LineCP5.DiamondNoise
/-!
# The single line with a distance-5 code under noise close to ideal in diamond norm

Gottesman, Section 15.2.2 (p. 284) with Section 15.8.2: in the independent error model every
location `L` performs a quantum operation `ℰ_L` on its qubits with `‖ℰ_L - 𝒰_L‖_◇ < ε_L`
(eq. (15.31)), and the threshold theorem holds for every such model. This file states the model
in this form for every kind of location (preparations, `CNOT`s, waits and measurements, each an
instrument on its qubits with a recorded bit) and proves the threshold of the `[[25, 1, 5]]`
tower on a single line for it, by eq. (15.33) in Kraus form (`DiamondKraus.instrKraus_close`).

## Main definitions

* `QCoh.LocChannels`: a quantum operation for every location, from its qubits to its qubits and a
  recorded bit; `QCoh.LocChannels.kraus`: the Kraus operators of the runs;
  `QCoh.LocChannels.M`: the Choi-Stinespring Kraus form.
* `QCoh.QNoise.ofChannels`: the coherent noise of channels within `ε` of the ideal ones in diamond
  norm, of amplitude `2 √ε`.
* `QCoh.DiamNoise`: independent noise, every location a channel within `ε` of the ideal instrument
  in diamond norm, as a class of coherent noise.

## Main statements

* `QCoh.DiamNoise.law_ofChannels`: the outcome distribution is the Born rule with the Kraus
  operators of the channels.
* `BS5Line.exists_level_wrongProb_diam_line`, `BS5Line.exists_level_statDist_diam_line_det`,
  `BS5Line.exists_level_statDist_diam_memLine` (**the single line, eq. (15.31)**): every
  diamond distance `ε₀ ≤ 10⁻¹²⁰ / 4` per location is below threshold.

## Conventions

The recorded bit of a location that is not a measurement is not read (`QCoh.regRec`); the
ideal instrument of a gate records `0`, and that of a preparation records the outcome of the
measurement by which it resets the qubit. A channel `ℰ` on the qubits of a gate enters as
`ℰ ⊗ |0⟩⟨0|`, at the same diamond distance.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2 (eqs. (15.31)-(15.38)), Theorem 15.5.
-/

open Matrix Finset DiamondKraus
open scoped MatrixOrder ComplexOrder

namespace QCoh

open CSSTower HTower STower CoherentTower

section Model

section Lift

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- The qubits of a location (at most two) have at most four configurations. -/
theorem card_opSupp_fun_le (op : Op Q) : Fintype.card (opSupp op → F2) ≤ 4 := by
  have h : (opSupp op).card ≤ 2 := by
    cases op with
    | cnot a c _ => exact (card_insert_le _ _).trans (by simp)
    | _ => simp [opSupp]
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  calc 2 ^ (opSupp op).card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h
    _ = 4 := by norm_num

/-- **A bound on the qubits of `S` lifts to the register**: if `c 1 - A ≥ 0` on the qubits of
`S` and `c ≤ r`, then `r 1 - A ⊗ 1 ≥ 0` on the register. -/
theorem posSemidef_smul_one_sub_liftLoc {S : Finset Q} {A : Matrix (S → F2) (S → F2) ℂ}
    {c r : ℝ} (hA : ((c : ℂ) • (1 : Matrix (S → F2) (S → F2) ℂ) - A).PosSemidef) (hcr : c ≤ r) :
    ((r : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) - liftLoc S A).PosSemidef := by
  have h : (r : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) - liftLoc S A =
      liftLoc S (((r - c : ℝ) : ℂ) • 1 + ((c : ℂ) • 1 - A)) := by
    rw [liftLoc_add, liftLoc_sub, liftLoc_smul, liftLoc_smul, liftLoc_one, Complex.ofReal_sub,
      sub_smul]
    abel
  rw [h]
  exact posSemidef_liftLoc
    ((PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hcr))).add hA)

/-- The entries of a lifted matrix times a matrix: `((M ⊗ 1) Y)_{x z}` sums over the
configurations of `S` glued with `x` off `S`. -/
theorem liftLoc_mul_apply {S : Finset Q} (M : Matrix (S → F2) (S → F2) ℂ)
    (Y : Matrix (Q → F2) (Q → F2) ℂ) (x z : Q → F2) :
    (liftLoc S M * Y) x z = ∑ a, M (fun s => x s) a * Y (glue S a x) z := by
  rw [Matrix.mul_apply]
  have h : ∀ w, liftLoc S M x w * Y w z =
      if ∀ q, q ∉ S → w q = x q then M (fun s => x s) (fun s => w s) * Y w z else 0 := by
    intro w
    simp only [liftLoc, of_apply]
    by_cases hw : ∀ q, q ∉ S → w q = x q
    · rw [ite_eq_left fun q hq => (hw q hq).symm, ite_eq_left hw]
    · rw [ite_eq_right fun h => hw fun q hq => (h q hq).symm, ite_eq_right hw, zero_mul]
  rw [sum_congr rfl fun w _ => h w, sum_ite_agree]
  simp only [restrict_glue]

/-- The entries of a matrix times the adjoint of a lifted matrix: `(Y (M ⊗ 1)ᴴ)_{z x'}` sums
over the configurations of `S` glued with `x'` off `S`. -/
theorem mul_conjTranspose_liftLoc_apply {S : Finset Q} (M : Matrix (S → F2) (S → F2) ℂ)
    (Y : Matrix (Q → F2) (Q → F2) ℂ) (z x' : Q → F2) :
    (Y * (liftLoc S M)ᴴ) z x' = ∑ a, Y z (glue S a x') * star (M (fun s => x' s) a) := by
  rw [Matrix.mul_apply]
  have h : ∀ w, Y z w * (liftLoc S M)ᴴ w x' =
      if ∀ q, q ∉ S → w q = x' q then Y z w * star (M (fun s => x' s) (fun s => w s))
      else 0 := by
    intro w
    simp only [conjTranspose_apply, liftLoc, of_apply]
    by_cases hw : ∀ q, q ∉ S → w q = x' q
    · rw [ite_eq_left fun q hq => (hw q hq).symm, ite_eq_left hw]
    · rw [ite_eq_right fun h => hw fun q hq => (h q hq).symm, ite_eq_right hw, star_zero, mul_zero]
  rw [sum_congr rfl fun w _ => h w, sum_ite_agree]
  simp only [restrict_glue]

/-- **A lifted conjugation acts block by block**: the entry `(x, x')` of `(M ⊗ 1) X (M ⊗ 1)ᴴ` is
the entry on `S` of `M X_{x x'} Mᴴ`, where `X_{x x'}` is the block of `X` at the configurations
of `x` and `x'` off `S`. -/
theorem liftLoc_conj_apply {S : Finset Q} (M : Matrix (S → F2) (S → F2) ℂ)
    (X : Matrix (Q → F2) (Q → F2) ℂ) (x x' : Q → F2) :
    (liftLoc S M * X * (liftLoc S M)ᴴ) x x' =
      (M * Matrix.of (fun a a' => X (glue S a x) (glue S a' x')) * Mᴴ)
        (fun s => x s) (fun s => x' s) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, liftLoc_mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_conjTranspose_liftLoc_apply, Matrix.mul_apply]
  simp only [of_apply, conjTranspose_apply]

end Lift

section Conj

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Conjugation** `X ↦ M X Mᴴ` by a square matrix, a monoid homomorphism into the linear
maps of the matrices. -/
noncomputable def conjHom : Matrix n n ℂ →* Module.End ℂ (Matrix n n ℂ) where
  toFun M :=
    { toFun := fun X => M * X * Mᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  map_one' := LinearMap.ext fun X => by
    change 1 * X * 1ᴴ = X
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' M N := LinearMap.ext fun X => by
    change M * N * X * (M * N)ᴴ = M * (N * X * Nᴴ) * Mᴴ
    simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation by `M` sends `X` to `M X Mᴴ`. -/
theorem conjHom_apply (M X : Matrix n n ℂ) : conjHom M X = M * X * Mᴴ := rfl

/-- **The Born weight of a vector after an operator** is the trace of the conjugated projector:
`∑_y |(K φ)_y|² = tr (K |φ⟩⟨φ| Kᴴ)`. -/
theorem ofReal_sum_normSq_mulVec (K : Matrix n n ℂ) (φ : n → ℂ) :
    ((∑ y, Complex.normSq ((K *ᵥ φ) y) : ℝ) : ℂ) =
      (conjHom K (vecMulVec φ (star φ))).trace := by
  rw [conjHom_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, Complex.ofReal_sum,
    Matrix.trace]
  refine sum_congr rfl fun y _ => ?_
  rw [diag_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj]

end Conj

variable {Out : Type}

/-- The labels of the environment of the Kraus form: a pair of configurations of the register
with a bit, read on the qubits of each location (`DiamondKraus.locLabel`). -/
abbrev DLabel (Q : Type) : Type := ((Q → F2) × Bool) × (Q → F2)

/-- The ideal instrument of the location `l` on its own qubits. -/
noncomputable def idealLoc (D : STower.Circuit Out) (l : D.L) (b : Bool) :
    Matrix (opSupp (opOf D l) → F2) (opSupp (opOf D l) → F2) ℂ :=
  restrLoc (opSupp (opOf D l)) (idealK D (l, opOf D l) b)

/-- **The conjugations by the Kraus operators of the runs, summed over the labels**, compose
the summed conjugations of the locations in the order of the program. -/
theorem sum_conjHom_prog_prod {D : STower.Circuit Out} {α : D.L → Type} [∀ l, Fintype (α l)]
    (A : (l : D.L) → α l → Matrix (D.Q → F2) (D.Q → F2) ℂ) :
    ∑ ι : (l : D.L) → α l, conjHom (D.prog.map fun x => A x.1 (ι x.1)).reverse.prod =
      evolS D (Module.End ℂ (Matrix (D.Q → F2) (D.Q → F2) ℂ)) fun l =>
        ∑ i, conjHom (A l i) := by
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun ι _ => ?_
  rw [evolS_apply, map_list_prod, List.map_reverse, List.map_map]
  rfl

/-- The operations of the locations of a circuit in the independent error model: a quantum operation
from the qubits of every location to its qubits and a recorded bit. -/
abbrev LocChannels (D : STower.Circuit Out) : Type 1 :=
  (l : D.L) → KrausFamily (opSupp (opOf D l) → F2) ((opSupp (opOf D l) → F2) × Bool)

namespace LocChannels

variable {D : STower.Circuit Out} {ε : ℝ} (T : LocChannels D)

/-- The Kraus operator `i` of the location `l` with the recorded bit `b`, on the register. -/
noncomputable def locK (l : D.L) (i : (T l).Index) (b : Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  liftLoc (opSupp (opOf D l)) (Matrix.of fun y a => (T l).op i (y, b) a)

/-- The Kraus operator of a run with the Kraus indices `ι` and the records `s`. -/
noncomputable def kraus (ι : (l : D.L) → (T l).Index) (s : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  (D.prog.map fun x => T.locK x.1 (ι x.1) (s x.1)).reverse.prod

/-- The Kraus operators of the Kraus form: those of the Choi-Stinespring isometry of the
channel of the location, on the register, for the labels read on the qubits of the location. -/
noncomputable def M (l : D.L) (k : DLabel D.Q) (b : Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  (locLabel (opSupp (opOf D l)) k).elim 0 fun e => liftLoc _ (instrKraus (T l) e b)

/-- The amplitudes of the Kraus form: those of the Choi-Stinespring purification of the ideal
instrument. They depend on the circuit only. -/
noncomputable def amp (D : STower.Circuit Out) (l : D.L) (k : DLabel D.Q) (b : Bool) : ℂ :=
  (locLabel (opSupp (opOf D l)) k).elim 0 fun e => instrAmp (idealLoc D l) e b

/-- The Kraus operators of the Kraus form act on the qubits of their location. -/
theorem isLocal_M : ∀ x ∈ D.prog, ∀ k b,
    IsLocalMat (opSupp x.2) (T.M x.1 k b) := by
  intro x hx k b
  rw [← opOf_eq' D hx, M]
  cases locLabel (opSupp (opOf D x.1)) k with
  | none => exact isLocalMat_zero _
  | some e => exact isLocalMat_liftLoc _

/-- The Kraus form is trace preserving at every location. -/
theorem sum_conj_M (hT : ∀ l, (T l).IsTP) (l : D.L) :
    ∑ k, ∑ b, (T.M l k b)ᴴ * T.M l k b = 1 := by
  have h : ∀ k, ∑ b, (T.M l k b)ᴴ * T.M l k b = (locLabel (opSupp (opOf D l)) k).elim 0
      fun e => ∑ b, liftLoc _ ((instrKraus (T l) e b)ᴴ * instrKraus (T l) e b) := by
    intro k
    simp only [M]
    cases locLabel (opSupp (opOf D l)) k with
    | none => simp
    | some e => simp [liftLoc_mul, liftLoc_conjTranspose]
  rw [sum_congr rfl fun k _ => h k, sum_locLabel, ← liftLoc_one (S := opSupp (opOf D l)),
    ← sum_instrKraus_conj (hT l), liftLoc_sum]
  exact sum_congr rfl fun e _ => (liftLoc_sum _ _).symm

/-- **Eq. (15.33) from eq. (15.31) at a location**: the Kraus operators of a location within
`ε` of the ideal one in diamond norm are within `2 √ε` of the ideal ones (a location acts on
at most two qubits). -/
theorem close_M (hε : 0 ≤ ε) (hclose : ∀ l, IndependentNoise.diamondNorm
    ((T l).map - (instrFamily (idealLoc D l)).map) ≤ ε) : ∀ x ∈ D.prog,
    ((((2 * Real.sqrt ε) ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
      ∑ k, ∑ b, (T.M x.1 k b - amp D x.1 k b • idealK D x b)ᴴ *
        (T.M x.1 k b - amp D x.1 k b • idealK D x b)).PosSemidef := by
  intro x hx
  have hK : ∀ b, idealK D x b = liftLoc (opSupp (opOf D x.1)) (idealLoc D x.1 b) := by
    intro b
    have hloc : IsLocalMat (opSupp (opOf D x.1)) (idealK D x b) := by
      rw [opOf_eq' D hx]
      exact isLocalMat_skraus _ _ _ _ _ _
    rw [idealLoc, opOf_eq D hx, liftLoc_restrLoc hloc]
  have hterm : ∀ k, ∑ b, (T.M x.1 k b - amp D x.1 k b • idealK D x b)ᴴ *
      (T.M x.1 k b - amp D x.1 k b • idealK D x b) =
      (locLabel (opSupp (opOf D x.1)) k).elim 0 fun e => liftLoc _
        (∑ b, (instrKraus (T x.1) e b - instrAmp (idealLoc D x.1) e b • idealLoc D x.1 b)ᴴ *
          (instrKraus (T x.1) e b - instrAmp (idealLoc D x.1) e b • idealLoc D x.1 b)) := by
    intro k
    simp only [M, amp, hK]
    cases locLabel (opSupp (opOf D x.1)) k with
    | none => simp
    | some e => simp only [Option.elim_some, liftLoc_sum, liftLoc_mul, liftLoc_conjTranspose,
        liftLoc_sub, liftLoc_smul]
  rw [sum_congr rfl fun k _ => hterm k, sum_locLabel, ← liftLoc_sum]
  refine posSemidef_smul_one_sub_liftLoc
    (instrKraus_close (T x.1) (idealLoc D x.1) (hclose x.1)) ?_
  calc (Fintype.card (opSupp (opOf D x.1) → F2) : ℝ) * ε ≤ 4 * ε := by
        gcongr
        exact_mod_cast card_opSupp_fun_le _
    _ = (2 * Real.sqrt ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε]
        norm_num

/-- **The Kraus form and the channel have the same map at every location**, for every
recorded bit: `∑_k M_k X M_kᴴ = ∑_i T_i X T_iᴴ`. -/
theorem sum_conjHom_M (l : D.L) (b : Bool) :
    ∑ k, conjHom (T.M l k b) = ∑ i, conjHom (T.locK l i b) := by
  have h : ∀ k, conjHom (T.M l k b) = (locLabel (opSupp (opOf D l)) k).elim 0
      fun e => conjHom (liftLoc _ (instrKraus (T l) e b)) := by
    intro k
    simp only [M]
    cases locLabel (opSupp (opOf D l)) k with
    | none => exact LinearMap.ext fun X => by simp [conjHom_apply]
    | some e => rfl
  rw [sum_congr rfl fun k _ => h k, sum_locLabel]
  refine LinearMap.ext fun X => Matrix.ext fun x x' => ?_
  simp only [LinearMap.sum_apply, Matrix.sum_apply, conjHom_apply, liftLoc_conj_apply, locK]
  rw [← instrKraus_spec, KrausFamily.map_apply, Matrix.sum_apply]
  rfl

/-- **The Kraus form has the weights of the channels at every register**: the Born weight of
the register `s` depends on the channels of the locations only. -/
theorem sum_kraus_M (φ : (D.Q → F2) → ℂ) (s : D.L → Bool) :
    ∑ κ : D.L → DLabel D.Q, ∑ y, Complex.normSq
        (((D.prog.map fun x => T.M x.1 (κ x.1) (s x.1)).reverse.prod *ᵥ φ) y) =
      ∑ ι : (l : D.L) → (T l).Index, ∑ y, Complex.normSq ((T.kraus ι s *ᵥ φ) y) := by
  have hL : ∑ κ : D.L → DLabel D.Q,
        conjHom (D.prog.map fun x => T.M x.1 (κ x.1) (s x.1)).reverse.prod =
      evolS D _ fun l => ∑ k, conjHom (T.M l k (s l)) :=
    sum_conjHom_prog_prod fun l k => T.M l k (s l)
  have hR : ∑ ι : (l : D.L) → (T l).Index, conjHom (T.kraus ι s) =
      evolS D _ fun l => ∑ i, conjHom (T.locK l i (s l)) :=
    sum_conjHom_prog_prod fun l i => T.locK l i (s l)
  have hM : (fun l => ∑ k, conjHom (T.M l k (s l))) =
      fun l => ∑ i, conjHom (T.locK l i (s l)) :=
    funext fun l => T.sum_conjHom_M l (s l)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [ofReal_sum_normSq_mulVec]
  rw [← trace_sum, ← trace_sum, ← LinearMap.sum_apply, ← LinearMap.sum_apply, hL, hR, hM]

end LocChannels

namespace QNoise

variable {D : STower.Circuit Out} {ε : ℝ}

/-- **The coherent noise of channels close to ideal in diamond norm** (Gottesman §15.8.2,
eqs. (15.31) and (15.33)): every location `l` performs a quantum operation of its own, a
trace-preserving channel `T l` from its qubits to its qubits and a recorded bit, within `ε` in
diamond norm of the ideal instrument `X ↦ ∑_b K_b X K_bᴴ ⊗ |b⟩⟨b|` of the location. The noise is
the purification of the Choi-Stinespring Kraus form, of amplitude `2 √ε`. -/
noncomputable def ofChannels (hε : 0 ≤ ε) (T : LocChannels D) (hT : ∀ l, (T l).IsTP)
    (hclose : ∀ l, IndependentNoise.diamondNorm
      ((T l).map - (instrFamily (idealLoc D l)).map) ≤ ε) :
    QNoise D (Bath (DLabel D.Q)) (2 * Real.sqrt ε) :=
  .ofInstruments (by positivity) T.M (LocChannels.amp D) T.isLocal_M
    (T.sum_conj_M hT) (T.close_M hε hclose)

/-- **The outcome distribution of channels** (the Born rule), on the input `φ` and read out through
`f`: the total weight `‖K_{ι, s} φ‖²` of the runs whose register `s` is read out as `o`, summed
over the Kraus indices `ι` of the channels. It does not depend on the Kraus operators chosen for
the channels. -/
theorem lawOn_ofChannels [DecidableEq Out] (hε : 0 ≤ ε) (T : LocChannels D)
    (hT : ∀ l, (T l).IsTP) (hclose : ∀ l, IndependentNoise.diamondNorm
      ((T l).map - (instrFamily (idealLoc D l)).map) ≤ ε)
    (φ : (D.Q → F2) → ℂ) (f : (D.L → Bool) → Out) (o : Out) :
    (ofChannels hε T hT hclose).lawOn φ f o =
      ∑ ι : (l : D.L) → (T l).Index, ∑ s with f s = o, ∑ y,
        Complex.normSq ((T.kraus ι s *ᵥ φ) y) := by
  rw [ofChannels, lawOn_ofInstruments, Finset.sum_comm, Finset.sum_comm (s := univ)]
  exact Finset.sum_congr rfl fun s _ => T.sum_kraus_M φ s

/-- **Independent noise close to ideal in diamond norm is a class of coherent noise**: the noise
comes from channels of the locations within `ε` of the ideal ones (`QCoh.QNoise.ofChannels`). -/
def IsChannels (ε : ℝ) (N : QNoise D (Bath (DLabel D.Q)) (2 * Real.sqrt ε)) : Prop :=
  ∃ (hε : 0 ≤ ε) (T : LocChannels D) (hT : ∀ l, (T l).IsTP)
    (hclose : ∀ l, IndependentNoise.diamondNorm
      ((T l).map - (instrFamily (idealLoc D l)).map) ≤ ε),
    N = ofChannels hε T hT hclose

/-- Noise close to ideal in diamond norm is independent noise in Kraus form. -/
theorem IsChannels.isKraus {N : QNoise D (Bath (DLabel D.Q)) (2 * Real.sqrt ε)}
    (h : N.IsChannels ε) : N.IsKraus := by
  obtain ⟨hε, T, hT, hclose, rfl⟩ := h
  exact isKraus_ofInstruments

end QNoise

/-- **Independent noise close to ideal in diamond norm** (Gottesman §15.8.2, eq. (15.31)), as a
class of coherent noise: every location `l` performs a quantum operation of its own, a
trace-preserving channel from its qubits to its qubits and a recorded bit, within `ε` in diamond
norm of the ideal instrument of the location. The noise with given channels is
`QCoh.DiamNoise.ofChannels`. -/
abbrev DiamNoise (D : STower.Circuit Out) (ε : ℝ) : Type :=
  {N : QNoise D (Bath (DLabel D.Q)) (2 * Real.sqrt ε) // N.IsChannels ε}

namespace DiamNoise

variable {D : STower.Circuit Out} {ε : ℝ}

/-- **The noise of given channels of the locations** within `ε` of the ideal ones. -/
noncomputable def ofChannels (hε : 0 ≤ ε) (T : LocChannels D) (hT : ∀ l, (T l).IsTP)
    (hclose : ∀ l, IndependentNoise.diamondNorm
      ((T l).map - (instrFamily (idealLoc D l)).map) ≤ ε) : DiamNoise D ε :=
  ⟨.ofChannels hε T hT hclose, hε, T, hT, hclose, rfl⟩

/-- **The outcome distribution of the circuit with the noise**, from `|0…0⟩`. It is the Born rule
over the Kraus operators of the channels (`QCoh.DiamNoise.law_ofChannels`). -/
noncomputable def law [DecidableEq Out] (N : DiamNoise D ε) : Out → ℝ :=
  N.val.law

/-- **The outcome distribution of channels is the Born rule**: the total weight
`‖K_{ι, s} |0…0⟩‖²` of the runs whose register `s` is read out as `o`, summed over the Kraus
indices `ι` of the channels. -/
theorem law_ofChannels [DecidableEq Out] (hε : 0 ≤ ε) (T : LocChannels D)
    (hT : ∀ l, (T l).IsTP) (hclose : ∀ l, IndependentNoise.diamondNorm
      ((T l).map - (instrFamily (idealLoc D l)).map) ≤ ε) (o : Out) :
    (ofChannels hε T hT hclose).law o =
      ∑ ι : (l : D.L) → (T l).Index, ∑ s with D.readout (regRec D.prog s) = o, ∑ y,
        Complex.normSq ((T.kraus ι s *ᵥ fun u => if u = 0 then 1 else 0) y) :=
  QNoise.lawOn_ofChannels hε T hT hclose _ (fun s => D.readout (regRec D.prog s)) o

/-- Noise close to ideal in diamond norm is isometric. -/
theorem isIsometric (N : DiamNoise D ε) : N.val.IsIsometric :=
  N.property.isKraus.isIsometric

end DiamNoise

end Model

end QCoh

namespace BS5Line

open STower.Circuit (ofCSS ofCSS_bornLaw)

open QCoh CSSLine BS5Inj
open CSSTower (Circuit)

/-- A diamond distance `ε₀ ≤ 10⁻¹²⁰ / 4` per location gives the Kraus amplitude
`2 √ε₀ ≤ 10⁻⁶⁰`. -/
theorem two_mul_sqrt_le {ε₀ : ℝ} (hε₀' : ε₀ ≤ 1 / (4 * 10 ^ 120)) :
    2 * Real.sqrt ε₀ ≤ 1 / 10 ^ 60 := by
  have h : 2 * Real.sqrt ε₀ = Real.sqrt (4 * ε₀) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 60)]
  refine Real.sqrt_le_sqrt ?_
  calc 4 * ε₀ ≤ 4 * (1 / (4 * 10 ^ 120)) := by gcongr
    _ = (1 / 10 ^ 60) ^ 2 := by norm_num

/-- **Theorem 15.5 on a single line, the threshold, uniformly in the bath**: for every
amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0` there is a level from which the line tower under every
coherent non-Markovian noise of amplitude `q`, with any bath, gives an impossible outcome with
probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_line_uniform {Out : Type} [DecidableEq Out] [Finite Out]
    (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [Nontrivial H] (N : QNoise (ofCSS (lineTower X m).C) H q) (h₀ : H),
      wrongProbQ (ofCSS X.C) (ofCSS (lineTower X m).C) (N.evolution (initVec _ _ h₀)) ≤
        ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h0' : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card X.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card X.C.L)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + ε) (by linarith))
  refine ⟨m₀, fun m hm H _ _ _ N h₀ => (wrongProbQ_line_le X h0 hP m hq hq' N h₀).trans ?_⟩
  have hr := cohRate_nonneg hq m
  have h1 : (1 + cohRate q m) ^ Fintype.card X.C.L ≤ (1 + q / 2 ^ m) ^ Fintype.card X.C.L :=
    pow_le_pow_left₀ (by linarith) (by linarith [cohRate_le hq hq' m]) _
  have h2 : (1 : ℝ) ≤ (1 + cohRate q m) ^ Fintype.card X.C.L := one_le_pow₀ (by linarith)
  rw [← mul_pow]
  gcongr
  linarith [hm₀ m hm]

section Diamond

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The single line under independent noise close to ideal in diamond norm** (Gottesman,
Section 15.2.2 with Section 15.8.2, eq. (15.31)). Let `X` be a CSS circuit whose `CNOT`s act on
neighbours of a line and whose qubits are prepared first. For every `ε₀ ≤ 10⁻¹²⁰ / 4` and every
`ε > 0`, from some level on, the `[[25, 1, 5]]` line tower with every independent noise whose
locations (preparations, `CNOT`s and SWAP gates, waits, measurements) are within `ε₀` of the
ideal ones in diamond norm gives an outcome that the ideal logical circuit never produces with
probability at most `ε`. -/
theorem exists_level_wrongProb_diam_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (4 * 10 ^ 120))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : DiamNoise (ofCSS (lineTower X m).C) ε₀,
      ∑ o with X.C.bornLaw 0 o = 0, N.law o ≤ ε := by
  have hq : 0 ≤ 2 * Real.sqrt ε₀ := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProbQ_line_uniform X h0 hP hq (two_mul_sqrt_le hε₀)
    (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N => (sum_law_eq_wrongProbQ X.C N.val).trans_le ?_⟩
  have h := hm₀ m hm _ N.val (bathVac _)
  rwa [norm_bathVac, one_pow, mul_one, Real.sq_sqrt hε.le] at h

/-- **The single line under noise close to ideal in diamond norm, deterministic outcome**: the
outcome distribution of every high level is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDist_diam_line_det (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (4 * 10 ^ 120))
    {o : Out} (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : DiamNoise (ofCSS (lineTower X m).C) ε₀,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  classical
  have hdet' : ∀ o', o' ≠ o → (ofCSS X.C).bornLaw 0 o' = 0 := fun o' ho' =>
    (congrFun (ofCSS_bornLaw X.C 0) o').trans (hdet o' ho')
  have hpt : X.C.bornLaw 0 = PauliFrame.pointDistOn o :=
    (ofCSS_bornLaw X.C 0).symm.trans (bornLaw_eq_point (ofCSS X.C) hdet')
  have hq : 0 ≤ 2 * Real.sqrt ε₀ := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProbQ_line_uniform X h0 hP hq (two_mul_sqrt_le hε₀)
    (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N => ?_⟩
  have hn : ‖N.val.evolution (initVec _ _ (bathVac _))‖ = 1 := by
    rw [N.val.norm_evolution_initVec N.isIsometric, norm_bathVac]
  rw [hpt, DiamNoise.law, QNoise.law, statDist_outDistQ_point _ hn]
  have h := hm₀ m hm _ N.val (bathVac _)
  rw [norm_bathVac, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det (ofCSS X.C) _ _ hdet').symm) h

end Diamond

/-- **The memory on a single line, in the form of the book** (Gottesman, Section 15.2.2 with
eq. (15.31)). A qubit is prepared, stored for `T` time steps and measured. For every
`ε₀ ≤ 10⁻¹²⁰ / 4` and every `ε > 0`, from some level `m₀` on, the level `m` of its
`[[25, 1, 5]]` tower on a single line (all gates on neighbours), with every independent noise
whose locations are within `ε₀` of the ideal ones in diamond norm, gives the outcome `0` up to
statistical distance `ε`. -/
theorem exists_level_statDist_diam_memLine (T : ℕ) {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (4 * 10 ^ 120))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : DiamNoise (ofCSS (lineTower (memLine T) m).C) ε₀,
      statDist N.law (PauliFrame.pointDistOn false) ≤ ε := by
  have hlaw : (memLine T).C.bornLaw 0 = PauliFrame.pointDistOn false := by
    rw [Circuit.bornLaw_zero _ (prepFirst_of_firstPrep (firstPrep_memLine T)),
      CSSTower.noisy_ideal]
    have hg : (memC T).outcome 0 = fun _ => false := funext (outcome_memC T)
    funext x
    change CSSTower.lawOf ((memC T).outcome 0) x = _
    rw [hg]
    unfold CSSTower.lawOf PauliFrame.pointDistOn
    cases x <;> simp
  have hdet : ∀ o', o' ≠ false → (memLine T).C.bornLaw 0 o' = 0 := fun o' ho' => by
    rw [hlaw]
    simp [PauliFrame.pointDistOn, ho']
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_diam_line_det (memLine T) (lineNN_memLine T)
    (firstPrep_memLine T) hε₀ hdet hε
  exact ⟨m₀, fun m hm N => hlaw ▸ hm₀ m hm N⟩

end BS5Line
