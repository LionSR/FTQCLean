/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Purification
import FTQCLean.FT.Tower.CoherentCliffordPolylog

/-!
# The threshold for independent non-stochastic noise on the quantum Clifford tower

Gottesman's independent error model (Section 15.8.2) attaches to every location `L` a quantum
operation `ℰ_L` of its own, close to the ideal operation (eq. (15.31)), and states that the
threshold theorem holds for every such model: each operation is purified with its own
environment (eq. (15.33)), and the purified circuit is expanded in fault paths
(eqs. (15.34)-(15.38)). This file carries out this reduction for the quantum Clifford circuits of
`FTQCLean.FT.Tower.PhaseCircuit` and their concatenated Steane tower, on top of the coherent
threshold theorem `QCoh.exists_level_statDist_le_clifford`.

## The model

* `QCoh.ChanNoise`: every location `l` is an instrument with Kraus operators `M l k b` on the
  qubits of the location (`k` the Kraus label, `b` the recorded bit), trace preserving, and within
  `q` of the ideal instrument in the Kraus form of eq. (15.33): for amplitudes `c l k` with
  `∑_k |c l k|² = 1`, `∑_{k, b} (M l k b - c l k K_b)ᴴ (M l k b - c l k K_b) ≤ q²`. Measurement
  and preparation locations are included (a wrong record is part of the instrument).
* `QCoh.ChanNoise.law`: the outcome distribution of the circuit with this noise, by the Born rule
  over Kraus labels and records; `QCoh.ChanNoise.law_ideal`: for the ideal noise it is the Born
  law `STower.Circuit.bornLaw` of the circuit.

## The purification (`FTQCLean.FT.Noise.Purification`)

* `QCoh.Bath K`: the Hilbert space `ℓ²` of the finite words of Kraus labels, with the isometries
  `QCoh.bathS k` (prepend `k`) of pairwise orthogonal ranges (`QCoh.inner_bathS`).
* `QCoh.ChanNoise.toQNoise`: every location writes its Kraus label into the bath; its ideal part
  is the ideal location with the bath operator `∑_k c l k S_k`. This is coherent noise
  (`QCoh.QNoise`) of amplitude `q`, isometric (`toQNoise_isIsometric`) and with outcome-independent
  ideal bath dynamics (`toQNoise_bathIndep`).
* `QCoh.ChanNoise.outDistQ_toQNoise`: tracing out the bath gives back the outcome law of the
  independent noise, since the bath states of distinct label sequences are orthogonal.

## Main statements

* `QCoh.exists_level_statDist_chan_le` (**Theorem 15.5 for independent noise**): for a Clifford
  circuit acting on prepared qubits and every amplitude `q₀ < 1 / 10484640`, the outcome
  distribution of a high enough level of the tower is within `ε` of the ideal one.
* `QCoh.exists_level_polylog_statDist_chan`: the same with the polylogarithmic size bound.
* `QCoh.ampDamp`, `QCoh.exists_level_statDist_ampDamp_le` (the book's example): amplitude damping
  of strength `γ` after every location is independent noise of amplitude
  `√(2 - 2 √(1 - γ)) ≤ √(2 γ)`, below threshold when `2 γ < (1 / 10484640) ^ 2`.

The closeness of a location is given in the amplitude form of eq. (15.33);
`StinespringContinuity.exists_kraus_close` derives it from the diamond-norm bound (15.31) at a
unitary location of dimension `d`, with the amplitude `√(d ε)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.38), Theorem 15.5.
-/

open Matrix Finset
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### Independent channel noise -/

section Model

variable {Out : Type}

/-- **Independent noise on a Clifford circuit** (Gottesman §15.8.2, eqs. (15.31)-(15.33)): every
location `l` performs a quantum operation of its own, an instrument with the Kraus operators
`M l k b` on the qubits of the location (`k` a Kraus label, `b` the recorded bit), close to the
ideal instrument `idealK`: there are amplitudes `c l k` with `∑_k |c l k|² = 1` such that
`∑_{k, b} (M l k b - c l k K_b)ᴴ (M l k b - c l k K_b) ≤ q²`. This is eq. (15.33) in Kraus form:
the columns of the Stinespring isometry `V_L = ∑_k M_k ⊗ |k⟩` and of the purification
`U_L ⊗ |c⟩` of the ideal location are within `q` in operator norm.

**Restriction:** the closeness is given in this amplitude form, not as the diamond-norm bound
(15.31); `StinespringContinuity.exists_kraus_close` derives it from (15.31) at a unitary
location of dimension `d`, with `q = √(d ε)`. -/
structure ChanNoise (D : STower.Circuit Out) (K : Type) [Fintype K] (q : ℝ) where
  /-- The Kraus operators of every location, with their label and recorded bit. -/
  M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ
  /-- The amplitudes of the purification of the ideal location in the environment. -/
  c : D.L → K → ℂ
  /-- Every location acts on its own qubits only. -/
  isLocal : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b)
  /-- Every location is trace preserving. -/
  sum_conj : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1
  /-- The environment state of the ideal location is normalized. -/
  norm_c : ∀ l, ∑ k, ‖c l k‖ ^ 2 = 1
  /-- Every location is within `q` of the ideal one (eq. (15.33) in Kraus form). -/
  close : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
    ∑ k, ∑ b, (M x.1 k b - c x.1 k • idealK D x b)ᴴ *
      (M x.1 k b - c x.1 k • idealK D x b)).PosSemidef

namespace ChanNoise

variable {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}

/-- The Kraus operator of a run of the noisy circuit with the Kraus labels `κ` and the records
`s`: the time-ordered product of the Kraus operators of the locations. -/
noncomputable def kraus (N : ChanNoise D K q) (κ : D.L → K) (s : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  (D.prog.map fun x => N.M x.1 (κ x.1) (s x.1)).reverse.prod

/-- **The outcome distribution of the circuit with independent noise** (the Born rule): the
probability of the outcome `o` is the total weight `‖K_{κ, s} |0…0⟩‖²` of the runs whose record
`s` is read out as `o`, summed over the Kraus labels `κ`. -/
noncomputable def law [DecidableEq Out] (N : ChanNoise D K q) (o : Out) : ℝ :=
  ∑ κ : D.L → K, ∑ s with D.readout (regRec D.prog s) = o, ∑ y,
    Complex.normSq ((N.kraus κ s *ᵥ fun u => if u = 0 then 1 else 0) y)

/-- The ideal circuit as independent noise: every location performs its ideal instrument, with a
single Kraus label. -/
noncomputable def ideal (D : STower.Circuit Out) : ChanNoise D Unit 0 where
  M l _ b := idealK D (l, opOf D l) b
  c _ _ := 1
  isLocal x hx _ b := by
    rw [opOf_eq' D hx]
    exact isLocalMat_skraus _ _ _ _ _ _
  sum_conj l := by
    have h := sum_idealK_conj D (l, opOf D l)
    rw [Complex.ofReal_one, one_smul] at h
    rw [Fintype.sum_unique]
    exact h
  norm_c _ := by simp
  close x hx := by
    simp only [opOf_eq D hx, one_smul, sub_self, conjTranspose_zero, Matrix.zero_mul,
      sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero, zero_smul]
    exact PosSemidef.zero

/-- A left fold multiplying on the left is the reversed product. -/
theorem foldl_mul_eq {α β : Type*} [Monoid α] (f : β → α) (P : List β) (A : α) :
    P.foldl (fun M x => f x * M) A = (P.map f).reverse.prod * A := by
  induction P generalizing A with
  | nil => simp
  | cons x P ih => simp [ih, List.prod_append, mul_assoc]

/-- The Kraus operators of the ideal noise are those of the circuit without faults. -/
theorem kraus_ideal (D : STower.Circuit Out) (κ : D.L → Unit) (s : D.L → Bool) :
    (ideal D).kraus κ s = D.krausOf 0 s := by
  rw [kraus, STower.Circuit.krausOf, skprod, foldl_mul_eq, mul_one]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  change idealK D (x.1, opOf D x.1) (s x.1) = _
  rw [opOf_eq D hx]
  rfl

/-- The record read from the register is the record of the branch without faults. -/
theorem regRec_eq_qrecord (D : STower.Circuit Out) (s : D.L → Bool) :
    regRec D.prog s = D.qrecord 0 s :=
  foldl_congr_mem (fun x _ _ => by
    rw [Pi.zero_apply, flipOf_zero, bool_add_false]) 0

/-- A matrix applied to the first basis vector gives its first column. -/
theorem mulVec_vac_apply {n : Type} [Fintype n] [DecidableEq n] [Zero n]
    (A : Matrix n n ℂ) (y : n) : (A *ᵥ fun u => if u = 0 then 1 else 0) y = A y 0 := by
  simp [mulVec, dotProduct]

/-- **The outcome distribution of the ideal noise is the Born law of the circuit.** -/
theorem law_ideal [DecidableEq Out] (D : STower.Circuit Out) :
    (ideal D).law = D.bornLaw 0 := by
  funext o
  rw [law, Fintype.sum_unique, STower.Circuit.bornLaw]
  have h1 : ∀ r, (if D.readout r = o then D.recDist 0 r else 0) =
      ∑ m, if D.qrecord 0 m = r then (if D.readout r = o then D.branchProb 0 m else 0) else 0 :=
    fun r => by
      rw [STower.Circuit.recDist]
      split_ifs with h
      · rfl
      · simp
  simp only [h1]
  conv_rhs => rw [sum_comm]
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _), regRec_eq_qrecord, STower.Circuit.branchProb]
  simp only [kraus_ideal, mulVec_vac_apply]

variable [DecidableEq K]

/-- **The purification of independent noise** (eq. (15.33)): the location `l` acts on register,
qubits and the bath `Bath K` by `V_l = ∑_k slotOp l (M l k) (S k)`, writing its Kraus label into
the bath with the isometry `S k`; its ideal part is the ideal location with the bath operator
`∑_k c l k S k`, the purification of the ideal location. This is coherent noise of amplitude
`q`. -/
noncomputable def toQNoise (N : ChanNoise D K q) (hq : 0 ≤ q) : QNoise D (Bath K) q :=
  .ofKraus hq N.M (fun l k _ => N.c l k) bathS bathS_orth N.isLocal N.sum_conj N.close

/-- The ideal part of a purified location. -/
theorem toQNoise_G (N : ChanNoise D K q) (hq : 0 ≤ q) (l : D.L) :
    (N.toQNoise hq).G l = slotOp l (idealK D (l, opOf D l))
      fun _ => ∑ k, N.c l k • (bathS k).toContinuousLinearMap := rfl

/-- **The purified noise is isometric**: every location preserves the norm of the states whose
cell is clear. -/
theorem toQNoise_isIsometric (N : ChanNoise D K q) (hq : 0 ≤ q) :
    (N.toQNoise hq).IsIsometric :=
  QNoise.ofKraus_isIsometric

/-- **The ideal parts of the purified noise act on the bath independently of the outcome.** -/
theorem toQNoise_bathIndep (N : ChanNoise D K q) (hq : 0 ≤ q) :
    (N.toQNoise hq).BathIndep := fun x hx =>
  ⟨∑ k, N.c x.1 k • (bathS k).toContinuousLinearMap, by rw [toQNoise_G, opOf_eq D hx]⟩

/-- The evolution of the purified noise, expanded in the Kraus labels of all locations. -/
theorem toQNoise_evolution (N : ChanNoise D K q) (hq : 0 ≤ q) :
    (N.toQNoise hq).evolution = ∑ κ : D.L → K,
      (D.prog.map fun x => slotOp x.1 (N.M x.1 (κ x.1))
        fun _ => (bathS (κ x.1)).toContinuousLinearMap).reverse.prod :=
  QNoise.ofKraus_evolution

/-- **The final state of the purified noise**: its component at the configuration `p` is
`∑_κ (K_{κ, s} |0…0⟩)_y S_κ h₀`, `S_κ` the bath isometries along the run. -/
theorem toQNoise_evolution_apply (N : ChanNoise D K q) (hq : 0 ≤ q) (h₀ : Bath K)
    (p : Cfg D.L D.Q) :
    (N.toQNoise hq).evolution (initVec _ _ h₀) p = ∑ κ : D.L → K,
      (N.kraus κ p.1 *ᵥ fun u => if u = 0 then 1 else 0) p.2 •
        (D.prog.map fun x => (bathS (κ x.1)).toContinuousLinearMap).reverse.prod h₀ :=
  QNoise.ofKraus_evolution_apply _ h₀ p

/-- **The outcome distribution of the purified noise is the outcome law of the independent
noise**: tracing out the bath, which has recorded the Kraus labels in orthogonal states, gives
the Born rule over Kraus labels and records. -/
theorem outDistQ_toQNoise [DecidableEq Out] (N : ChanNoise D K q) (hq : 0 ≤ q) {h₀ : Bath K}
    (hn : ‖h₀‖ = 1) :
    outDistQ (readQ D) ((N.toQNoise hq).evolution (initVec _ _ h₀)) = N.law :=
  funext fun o => QNoise.outDistQ_ofKraus _ hn (fun s => D.readout (regRec D.prog s)) o

end ChanNoise

end Model

/-! ### The threshold -/

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- A normalized state of the bath. -/
noncomputable def bathVac (K : Type) [DecidableEq K] : Bath K := lp.single 2 [] 1

/-- The vacuum of the bath is normalized. -/
theorem norm_bathVac (K : Type) [DecidableEq K] : ‖bathVac K‖ = 1 := by
  rw [bathVac, lp.norm_single (by norm_num), norm_one]

/-- **Theorem 15.5 for independent noise** (Gottesman §15.8.2: "the threshold theorem holds for
all independent error models"), on the concatenated Steane tower of a Clifford circuit `C` whose
locations act on prepared qubits: for every amplitude `q₀ < 1 / 10484640` and every `ε > 0`, from
some level on, every independent noise whose locations are within `q₀` of the ideal ones (in the
Kraus form of eq. (15.33)) gives an outcome distribution within statistical distance `ε` of the
ideal one. -/
theorem exists_level_statDist_chan_le (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {K : Type} [Fintype K] {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ N : ChanNoise (towerS C L) K q₀, statDist N.law (C.bornLaw 0) ≤ ε := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_le_clifford (H := Bath K) C hC hq₀ hlt hε
  refine ⟨L₀, fun L hL N => ?_⟩
  have h := hL₀ L hL (N.toQNoise hq₀) (N.toQNoise_isIsometric hq₀) (N.toQNoise_bathIndep hq₀)
    (bathVac K) (norm_bathVac K)
  rwa [N.outDistQ_toQNoise hq₀ (norm_bathVac K)] at h

/-- **Theorem 15.5 for independent noise, with its overhead**: for a Clifford circuit `C` of `T`
locations acting on prepared qubits, every amplitude `0 < q < 1 / 10484640` and every accuracy
`0 < δ ≤ 1`, there is a level `L` at which every independent noise of amplitude `q` gives an
outcome distribution within statistical distance `5 δ` of the ideal one, and the level-`L`
circuit has at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`, `c = 10484640`. -/
theorem exists_level_polylog_statDist_chan (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {K : Type} [Fintype K] {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ N : ChanNoise (towerS C L) K q, statDist N.law (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  classical
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_statDist_clifford (H := Bath K) C hC hq hq1 hδ hδ1
  refine ⟨L, fun N => ?_, hcard⟩
  have h := hL (N.toQNoise hq.le) (N.toQNoise_isIsometric hq.le) (N.toQNoise_bathIndep hq.le)
    (bathVac K) (norm_bathVac K)
  rwa [N.outDistQ_toQNoise hq.le (norm_bathVac K)] at h

end Threshold

/-! ### The book's example: amplitude damping -/

section Damping

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The Kraus operators of amplitude damping of strength `γ` on a qubit, written with the Pauli
matrices `X`, `Z` of the qubit: `N₀ = diag (1, √(1 - γ))`, `N₁ = √γ |0⟩⟨1|`. -/
noncomputable def dampOp (γ : ℝ) (X Z : Matrix (Q → F2) (Q → F2) ℂ) :
    Bool → Matrix (Q → F2) (Q → F2) ℂ
  | false => (((1 + Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) • 1 +
      (((1 - Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) • Z
  | true => ((Real.sqrt γ / 2 : ℝ) : ℂ) • (X * ((1 : ℂ) • 1 + (-1 : ℂ) • Z))

variable {X Z : Matrix (Q → F2) (Q → F2) ℂ}

omit [DecidableEq Q] in
/-- Scaling a combination of `1` and `Z`. -/
theorem pauli_smul (Z : Matrix (Q → F2) (Q → F2) ℂ) (r α β : ℂ) :
    r • (α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z) = (r * α) • 1 + (r * β) • Z := by
  rw [smul_add, smul_smul, smul_smul]

omit [DecidableEq Q] in
/-- Adding two combinations of `1` and `Z`. -/
theorem pauli_add (Z : Matrix (Q → F2) (Q → F2) ℂ) (α β α' β' : ℂ) :
    (α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z) + (α' • 1 + β' • Z) =
      (α + α') • 1 + (β + β') • Z := by
  rw [add_smul, add_smul]
  abel

omit [DecidableEq Q] in
/-- Two combinations of `1` and `Z` with equal coefficients are equal. -/
theorem pauli_congr (Z : Matrix (Q → F2) (Q → F2) ℂ) {α β α' β' : ℂ} (h1 : α = α')
    (h2 : β = β') : α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z = α' • 1 + β' • Z := by
  rw [h1, h2]

omit [DecidableEq Q] in
/-- A combination of `1` and `Z` with coefficients `1` and `0` is `1`. -/
theorem pauli_eq_one (Z : Matrix (Q → F2) (Q → F2) ℂ) {α β : ℂ} (h1 : α = 1) (h2 : β = 0) :
    α • (1 : Matrix (Q → F2) (Q → F2) ℂ) + β • Z = 1 := by
  rw [h1, h2, one_smul, zero_smul, add_zero]

/-- `(a + b Z)ᴴ (a + b Z) = a² + b² + 2 a b Z` for real `a`, `b` and a Hermitian involution `Z`. -/
theorem conj_mul_pauli_real (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (a b : ℝ) :
    ((a : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) + (b : ℂ) • Z)ᴴ * ((a : ℂ) • 1 + (b : ℂ) • Z) =
      ((a : ℂ) * a + b * b) • 1 + (2 * (a : ℂ) * b) • Z := by
  rw [conj_mul_pauli Z hZ hZZ]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 2
  ring

/-- `N₁ᴴ N₁ = (γ / 2) (1 - Z)`, in the combination form. -/
theorem dampOp_true_conj (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hX : Xᴴ * X = 1) (γ : ℝ) :
    (dampOp γ X Z true)ᴴ * dampOp γ X Z true =
      ((Real.sqrt γ / 2 : ℝ) * (Real.sqrt γ / 2 : ℝ) * 2 : ℂ) • 1 +
        ((Real.sqrt γ / 2 : ℝ) * (Real.sqrt γ / 2 : ℝ) * (-2) : ℂ) • Z := by
  simp only [dampOp]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul]
  have h := conj_mul_pauli_real hZ hZZ 1 (-1)
  push_cast at h
  rw [h, pauli_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 2 <;> ring

/-- `N₀ - 1` as a combination of `1` and `Z`. -/
theorem dampOp_false_sub_one (γ : ℝ) :
    dampOp γ X Z false - 1 = (((1 + Real.sqrt (1 - γ)) / 2 - 1 : ℝ) : ℂ) • 1 +
      (((1 - Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) • Z := by
  simp only [dampOp, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

/-- The square of the complex coercion of a real square root. -/
theorem sq_sqrt_C {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) ^ 2 = x := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

/-- **Amplitude damping is a channel**: `N₀ᴴ N₀ + N₁ᴴ N₁ = 1`. -/
theorem sum_dampOp_conj (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hX : Xᴴ * X = 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ k, (dampOp γ X Z k)ᴴ * dampOp γ X Z k = 1 := by
  rw [Fintype.sum_bool, dampOp_true_conj hZ hZZ hX]
  change _ + (_ • 1 + _ • Z)ᴴ * (_ • 1 + _ • Z) = _
  rw [conj_mul_pauli_real hZ hZZ, pauli_add]
  have hs := sq_sqrt_C (by linarith : 0 ≤ 1 - γ)
  have hr := sq_sqrt_C hγ0
  push_cast at hs hr ⊢
  refine pauli_eq_one Z ?_ ?_
  · linear_combination hr / 2 + hs / 2
  · linear_combination (-1 / 2 : ℂ) * hr + (-1 / 2 : ℂ) * hs

omit [DecidableEq Q] in
/-- Subtracting a combination of `1` and `Z` from a multiple of `1`. -/
theorem pauli_sub (Z : Matrix (Q → F2) (Q → F2) ℂ) (c α β : ℂ) :
    c • (1 : Matrix (Q → F2) (Q → F2) ℂ) - (α • 1 + β • Z) = (c - α) • 1 + (-β) • Z := by
  rw [sub_smul, neg_smul]
  abel

/-- **Amplitude damping is close to the identity**: with `s = √(1 - γ)`,
`(N₀ - 1)ᴴ (N₀ - 1) + N₁ᴴ N₁ = (1 - s) (1 - Z) ≤ 2 - 2 s`. -/
theorem posSemidef_dampOp_close (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hX : Xᴴ * X = 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (((Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) ^ 2 : ℝ) : ℂ) • 1 -
      ((dampOp γ X Z false - 1)ᴴ * (dampOp γ X Z false - 1) +
        (dampOp γ X Z true)ᴴ * dampOp γ X Z true)).PosSemidef := by
  have hs1 : Real.sqrt (1 - γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hW := conj_mul_pauli_real hZ hZZ 1 1
  push_cast at hW
  have key : (((Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) ^ 2 : ℝ) : ℂ) • 1 -
      ((dampOp γ X Z false - 1)ᴴ * (dampOp γ X Z false - 1) +
        (dampOp γ X Z true)ᴴ * dampOp γ X Z true)) =
      (((1 - Real.sqrt (1 - γ)) / 2 : ℝ) : ℂ) •
        (((1 : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) + (1 : ℂ) • Z)ᴴ *
          ((1 : ℂ) • 1 + (1 : ℂ) • Z)) := by
    rw [hW, dampOp_false_sub_one, conj_mul_pauli_real hZ hZZ, dampOp_true_conj hZ hZZ hX,
      pauli_add, pauli_sub, pauli_smul, Real.sq_sqrt (by linarith)]
    have hs := sq_sqrt_C (by linarith : 0 ≤ 1 - γ)
    have hr := sq_sqrt_C hγ0
    push_cast at hs hr ⊢
    refine pauli_congr Z ?_ ?_
    · linear_combination (-1 / 2 : ℂ) * hs + (-1 / 2 : ℂ) * hr
    · linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hr
  rw [key]
  exact (posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast (by linarith :
    (0 : ℝ) ≤ (1 - Real.sqrt (1 - γ)) / 2))

/-- The amplitude damping operators act on the qubit `q` only. -/
theorem isLocalMat_dampOp {S : Finset Q} {q : Q} (hq : q ∈ S) (γ : ℝ) (k : Bool) :
    IsLocalMat S (dampOp γ (pmat (Pi.single q 1) 0) (pmat 0 (Pi.single q 1)) k) := by
  have hZ := isLocalMat_pmat (zero_mem_supF S) (single_mem_supF q 1 hq)
  have hX := isLocalMat_pmat (single_mem_supF q 1 hq) (zero_mem_supF S)
  cases k
  · exact ((isLocalMat_one S).smul _).add (hZ.smul _)
  · exact (hX.mul (((isLocalMat_one S).smul _).add (hZ.smul _))).smul _

/-- Composing every Kraus operator `K_b` of an instrument with the operators `N_k`. -/
theorem sum_conj_mul_mul {ι : Type*} [Fintype ι] (N : ι → Matrix (Q → F2) (Q → F2) ℂ)
    (Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ k, ∑ b, (N k * Kb b)ᴴ * (N k * Kb b) = ∑ b, (Kb b)ᴴ * (∑ k, (N k)ᴴ * N k) * Kb b := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- `c - ∑_b K_bᴴ B K_b` is positive semidefinite for an instrument `K` when `c - B` is. -/
theorem posSemidef_smul_one_sub_sum_conj (Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hK : ∑ b, (Kb b)ᴴ * Kb b = 1) {B : Matrix (Q → F2) (Q → F2) ℂ} {c : ℂ}
    (h : (c • 1 - B).PosSemidef) : (c • 1 - ∑ b, (Kb b)ᴴ * B * Kb b).PosSemidef := by
  have e : c • 1 - ∑ b, (Kb b)ᴴ * B * Kb b = ∑ b, (Kb b)ᴴ * (c • 1 - B) * Kb b := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← smul_sum, hK]
  rw [e]
  exact posSemidef_sum _ fun b _ => h.conjTranspose_mul_mul_same _

/-- Closeness of `N_k K_b` to `c_k K_b` from the closeness of `N_k` to `c_k`. -/
theorem posSemidef_close_mul {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ} (hK : ∑ b, (Kb b)ᴴ * Kb b = 1) {c : Bool → ℂ}
    {t : ℂ} (h : (t • 1 - ∑ k, (N k - c k • 1)ᴴ * (N k - c k • 1)).PosSemidef) :
    (t • 1 - ∑ k, ∑ b, (N k * Kb b - c k • Kb b)ᴴ * (N k * Kb b - c k • Kb b)).PosSemidef := by
  have e : ∀ k b, N k * Kb b - c k • Kb b = (N k - c k • 1) * Kb b := fun k b => by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [e]
  rw [sum_conj_mul_mul]
  exact posSemidef_smul_one_sub_sum_conj Kb hK h

end Damping

section AmpDamp

variable {Out : Type}

/-- The ideal Kraus operators of a location form an instrument. -/
theorem sum_idealK_conj' (D : STower.Circuit Out) (x : D.L × Op D.Q) :
    ∑ b, (idealK D x b)ᴴ * idealK D x b = 1 := by
  have h := sum_idealK_conj D x
  rwa [Complex.ofReal_one, one_smul] at h

/-- **Amplitude damping as independent noise** (Gottesman §15.8.2, the book's example): every
location of `D` is followed by amplitude damping of strength `γ` on its first qubit,
`N₀ = diag (1, √(1 - γ))`, `N₁ = √γ |0⟩⟨1|`, the Kraus label recording which. The ideal
purification has the environment state `|0⟩`, and the amplitude is `√(2 - 2 √(1 - γ))`. -/
noncomputable def ampDamp (D : STower.Circuit Out) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ChanNoise D Bool (Real.sqrt (2 - 2 * Real.sqrt (1 - γ))) where
  M l k b := dampOp γ (pmat (Pi.single (opQ (opOf D l)) 1) 0)
    (pmat 0 (Pi.single (opQ (opOf D l)) 1)) k * idealK D (l, opOf D l) b
  c _ k := if k then 0 else 1
  isLocal x hx k b := by
    rw [opOf_eq' D hx]
    exact (isLocalMat_dampOp (opQ_mem x.2) γ k).mul (isLocalMat_skraus _ _ _ _ _ _)
  sum_conj l := by
    rw [sum_conj_mul_mul, sum_dampOp_conj (pmat_single_conjTranspose' _) (pmatZ_mul_self _)
      (pmat_conjTranspose_mul_self _ _) hγ0 hγ1]
    simp only [Matrix.mul_one]
    exact sum_idealK_conj' D _
  norm_c _ := by simp
  close x hx := by
    rw [opOf_eq' D hx, Prod.mk.eta]
    refine posSemidef_close_mul (sum_idealK_conj' D x) ?_
    rw [Fintype.sum_bool, add_comm]
    simp only [Bool.false_eq_true, ite_false, ite_true, zero_smul, sub_zero, one_smul]
    exact posSemidef_dampOp_close (pmat_single_conjTranspose' _) (pmatZ_mul_self _)
      (pmat_conjTranspose_mul_self _ _) hγ0 hγ1

/-- The amplitude of amplitude damping is at most `√(2 γ)`. -/
theorem sqrt_two_sub_two_sqrt_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) ≤ Real.sqrt (2 * γ) := by
  refine Real.sqrt_le_sqrt ?_
  have h := Real.sqrt_le_sqrt (by nlinarith : (1 - γ) ^ 2 ≤ 1 - γ)
  rw [Real.sqrt_sq (by linarith)] at h
  linarith

variable [Fintype Out] [DecidableEq Out]

/-- **The threshold for amplitude damping** (Gottesman §15.8.2 with Theorem 15.5): for a Clifford
circuit `C` acting on prepared qubits, every damping strength with `2 γ < (1 / 10484640) ^ 2` and
every `ε > 0`, from some level of the tower on, the circuit with every location followed by
amplitude damping of strength `γ` has an outcome distribution within `ε` of the ideal one. -/
theorem exists_level_statDist_ampDamp_le (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlt : 2 * γ < (1 / 10484640) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, statDist (ampDamp (towerS C L) hγ0 hγ1).law (C.bornLaw 0) ≤ ε := by
  have hq : Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) < 1 / 10484640 :=
    (sqrt_two_sub_two_sqrt_le hγ0 hγ1).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr hlt)
  obtain ⟨L₀, h⟩ := exists_level_statDist_chan_le (K := Bool) C hC (Real.sqrt_nonneg _) hq hε
  exact ⟨L₀, fun L hL => h L hL _⟩

end AmpDamp

end QCoh
