/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.ExchangeEncodedUniversality
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# An entangling gate on two decoherence-free qubits from two-body exchange alone

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §18.1 (decoherence-free
subspaces; encoded universality from exchange interactions). `ExchangeEncodedUniversality` builds
every encoded two-qubit gate on two four-qubit DFS blocks, but its entangler is a *four-body* block
exchange. Here the entangler uses only two-body exchange pulses
`exchangeGate (swap j k) θ = e^{-iθ SWAP_{jk}} = cos θ - i sin θ SWAP_{jk}`.

## Model

Six physical qubits: block `A = {0, 1, 2}` and block `B = {3, 4, 5}`. The two logical qubits live
in the five-dimensional total-singlet subspace of the six qubits (the three-qubit DFS subsystem
codes of DiVincenzo–Bacon–Kempe–Burkard–Whaley, Nature 408 (2000), with the gauge spins of the
two blocks paired into a singlet). The codewords are integer combinations of products of three
singlets (`codeZ`):
* `|0 0⟩_L = |s⟩₀₁ |s⟩₃₄ |s⟩₂₅`,
* `|0 1⟩_L = |s⟩₀₁ (|s⟩₃₅|s⟩₂₄ + |s⟩₄₅|s⟩₂₃)`,
* `|1 0⟩_L = (|s⟩₀₂|s⟩₁₅ + |s⟩₁₂|s⟩₀₅) |s⟩₃₄`,
* `|1 1⟩_L = Σ |s⟩_{i2} |s⟩_{j5} |s⟩_{ī j̄}` over `i ∈ {0, 1}`, `j ∈ {3, 4}`, with `ī`, `j̄`
  the other qubit of the pair `{0, 1}`, resp. `{3, 4}`,

orthogonal with squared norms `8, 24, 24, 72` (`codeZ_orthogonal`, by `decide`); `sixEncoder`
is the normalized isometry. Logical qubit `a` is the singlet/non-singlet label of qubits `0, 1`,
logical qubit `b` that of qubits `3, 4`.

## Results

* `piKron_mul_sixEncoder`: `U^{⊗6} V = det(U)³ V` for every `2 × 2` matrix `U`: the code is a
  DFS against arbitrary collective noise.
* `permOp_firstSwap_mul_sixEncoder`, `permOp_secondSwap_mul_sixEncoder`: the in-block exchanges
  act on block `b` as `-Z` and `Z/2 + (√3/2) X` (the same as on the four-qubit DFS), so
  `exchangeGate_mul_sixEncoder` gives their pulses as encoded single-qubit rotations.
* `conjSwap_mul_sixEncoder`: the conjugated swap
  `C = W SWAP₂₅ W⁻¹`, `W = e^{iπ/4 SWAP₂₅} e^{-iπ/4 SWAP₂₃} e^{iπ/4 SWAP₄₅}` (three `√SWAP`
  pulses), preserves the code and acts on it as the controlled gate
  `entL = |0⟩⟨0| ⊗ (-Z) + |1⟩⟨1| ⊗ (Z/2 + (√3/2) Y)`. The identity is checked exactly over the
  Gaussian integers (`conjG_eq`, by kernel `decide`) and transferred to `ℂ`.
* `conjPulse_mul_sixEncoder`: the seven two-body pulses
  `conjPulse θ = W e^{-iθ SWAP₂₅} W⁻¹` act on the code as `e^{-iθ entL}`.
* `conjPulse_entangles`: for `sin θ ≠ 0` this gate maps the encoded product state
  `(|0⟩ + |1⟩)|0⟩` (`isProductState_plus_zero`) to an entangled encoded state.

## Restrictions

The gate preserves the total-singlet subspace only: it is not a gate on the full three-qubit
subsystem codes for arbitrary gauge states (the Fong–Wandzura sequence, QIC 11 (2011), is not
formalized), and the four-qubit-block code `dfs8Encoder` of `ExchangeAndRouting` is not treated
(numerically no three-pulse conjugation of a cross-block swap preserves it). Pulses are ideal
unitaries; noise during the pulses is not modelled.
-/

open Matrix
open scoped Kronecker

namespace ExchangeOnly

open NoiselessSubsystem ExchangeUniversality Universality

/-! ### The six-qubit code -/

section Code

/-- Configurations of six qubits; qubits `0, 1, 2` form block `A`, qubits `3, 4, 5` block `B`. -/
abbrev Six := Fin 6 → ZMod 2

/-- Labels `(a, b)` of the two encoded qubits. -/
abbrev Pair := ZMod 2 × ZMod 2

/-- The integer amplitudes of the four codewords `|a b⟩_L`, products of three singlets. -/
def codeZ : Matrix Six Pair ℤ := fun x ab ↦
  if ab.1 = 0 then
    if ab.2 = 0 then singletZ (x 0) (x 1) * singletZ (x 3) (x 4) * singletZ (x 2) (x 5)
    else singletZ (x 0) (x 1) * (singletZ (x 3) (x 5) * singletZ (x 2) (x 4) +
      singletZ (x 4) (x 5) * singletZ (x 2) (x 3))
  else
    if ab.2 = 0 then (singletZ (x 0) (x 2) * singletZ (x 1) (x 5) +
      singletZ (x 1) (x 2) * singletZ (x 0) (x 5)) * singletZ (x 3) (x 4)
    else singletZ (x 0) (x 2) * singletZ (x 3) (x 5) * singletZ (x 1) (x 4) +
      singletZ (x 0) (x 2) * singletZ (x 4) (x 5) * singletZ (x 1) (x 3) +
      singletZ (x 1) (x 2) * singletZ (x 3) (x 5) * singletZ (x 0) (x 4) +
      singletZ (x 1) (x 2) * singletZ (x 4) (x 5) * singletZ (x 0) (x 3)

/-- The squared norms `8, 24, 24, 72` of the codewords. -/
def codeNorm (ab : Pair) : ℤ :=
  8 * (if ab.1 = 0 then 1 else 3) * (if ab.2 = 0 then 1 else 3)

set_option maxRecDepth 10000 in
theorem codeZ_orthogonal : codeZᵀ * codeZ = diagonal codeNorm := by
  decide

/-- The encoder of two logical qubits into the six-qubit singlet space. -/
noncomputable def sixEncoder : Matrix Six Pair ℂ :=
  normalizedFrame codeZ codeNorm

theorem sixEncoder_isometry : sixEncoderᴴ * sixEncoder = 1 :=
  normalizedFrame_isometry codeZ_orthogonal (by decide)

/-- The scale `1` or `√3` of one encoded label. -/
noncomputable def rt (a : ZMod 2) : ℝ := if a = 0 then 1 else Real.sqrt 3

theorem rt_pos (a : ZMod 2) : 0 < rt a := by
  unfold rt
  split_ifs
  · exact one_pos
  · exact Real.sqrt_pos.mpr (by norm_num)

theorem codeNorm_cast (ab : Pair) : ((codeNorm ab : ℤ) : ℝ) = 8 * (rt ab.1 * rt ab.2) ^ 2 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rcases Matrix.zmod_two_cases ab.1 with h1 | h1 <;>
    rcases Matrix.zmod_two_cases ab.2 with h2 | h2 <;>
    simp [codeNorm, rt, h1, h2, h3] <;> norm_num

theorem sqrt_codeNorm (ab : Pair) :
    Real.sqrt (codeNorm ab : ℤ) = Real.sqrt 8 * (rt ab.1 * rt ab.2) := by
  rw [codeNorm_cast, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (mul_pos (rt_pos _) (rt_pos _)).le]

/-- The integer frame as a complex matrix. -/
def frameC : Matrix Six Pair ℂ := codeZ.map (Int.cast : ℤ → ℂ)

/-- The column scales of the encoder. -/
noncomputable def colScale (ab : Pair) : ℂ := (((Real.sqrt 8 * (rt ab.1 * rt ab.2))⁻¹ : ℝ) : ℂ)

theorem sixEncoder_eq : sixEncoder = frameC * diagonal colScale := by
  rw [sixEncoder, normalizedFrame, frameC]
  congr 2
  funext ab
  rw [colScale, sqrt_codeNorm]

/-- The scale `rt a * rt b` of a label, as a complex number. -/
noncomputable def rho (ab : Pair) : ℂ := ((rt ab.1 * rt ab.2 : ℝ) : ℂ)

theorem rho_ne_zero (ab : Pair) : rho ab ≠ 0 := by
  rw [rho, Complex.ofReal_ne_zero]
  exact (mul_pos (rt_pos _) (rt_pos _)).ne'

/-- **Transfer from the integer frame to the encoder**: if an operator acts on the integer
frame as `K`, and `K` and `K'` are related by the column scales (`K_{ij} ρ_i = ρ_j K'_{ij}`),
then it acts on the encoded qubits as `K'`. -/
theorem mul_sixEncoder_of_frame {A : Matrix Six Six ℂ} {K K' : Matrix Pair Pair ℂ}
    (h : A * frameC = frameC * K) (hK : ∀ i j, K i j * rho i = rho j * K' i j) :
    A * sixEncoder = sixEncoder * K' := by
  rw [sixEncoder_eq, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext i j
  rw [mul_diagonal, diagonal_mul]
  have h8 : ((Real.sqrt 8 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr : ∀ a, ((rt a : ℝ) : ℂ) ≠ 0 := fun a ↦ Complex.ofReal_ne_zero.mpr (rt_pos a).ne'
  have hij := hK i j
  have := hr i.1; have := hr i.2; have := hr j.1; have := hr j.2
  simp only [colScale, Complex.ofReal_inv, Complex.ofReal_mul]
  simp only [rho, Complex.ofReal_mul] at hij
  field_simp
  linear_combination hij

/-- A permutation acting on the integer frame through an integer matrix `K / n`. -/
theorem permOp_mul_frameC {σ : Equiv.Perm (Fin 6)} {K : Matrix Pair Pair ℤ} {n : ℤ} (hn : n ≠ 0)
    (h : ∀ x ab, n * codeZ (x ∘ σ) ab = (codeZ * K) x ab) :
    permOp σ * frameC = frameC * ((1 / (n : ℂ)) • K.map (Int.cast : ℤ → ℂ)) := by
  ext x ab
  rw [permOp_mul_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have hx := congrArg (Int.cast : ℤ → ℂ) (h x ab)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [Int.cast_mul, Matrix.mul_apply, Int.cast_sum] at hx
  simp only [frameC, map_apply, Matrix.mul_apply, map_apply]
  rw [← hx]
  field_simp

end Code

/-! ### Exchanges inside a block -/

section InBlock

/-- The integer action `diag(∓1)` of an exchange of the first pair of a block. -/
def kFirst (b : Bool) : Matrix Pair Pair ℤ :=
  diagonal fun ab ↦ if (if b then ab.2 else ab.1) = 0 then -1 else 1

/-- The integer matrix `[[1, 3], [1, -1]]` of the second exchange of a block, times `2`. -/
def kk (a c : ZMod 2) : ℤ := if a = 0 then (if c = 0 then 1 else 3) else (if c = 0 then 1 else -1)

/-- The integer action of an exchange of the second pair of a block, times `2`. -/
def kSecond : Bool → Matrix Pair Pair ℤ
  | false => Matrix.of fun i j ↦ if i.2 = j.2 then kk i.1 j.1 else 0
  | true => Matrix.of fun i j ↦ if i.1 = j.1 then kk i.2 j.2 else 0

/-- The exchanges inside the blocks: `(0 1)`, `(1 2)` in `A` and `(3 4)`, `(4 5)` in `B`. -/
def firstSwap : Bool → Equiv.Perm (Fin 6)
  | false => Equiv.swap 0 1
  | true => Equiv.swap 3 4

/-- The second exchange of each block. -/
def secondSwap : Bool → Equiv.Perm (Fin 6)
  | false => Equiv.swap 1 2
  | true => Equiv.swap 4 5

set_option maxRecDepth 10000 in
theorem codeZ_firstSwap (b : Bool) :
    ∀ x ab, (1 : ℤ) * codeZ (x ∘ firstSwap b) ab = (codeZ * kFirst b) x ab := by
  cases b <;> decide +kernel

set_option maxRecDepth 10000 in
theorem codeZ_secondSwap (b : Bool) :
    ∀ x ab, (2 : ℤ) * codeZ (x ∘ secondSwap b) ab = (codeZ * kSecond b) x ab := by
  cases b <;> decide +kernel

/-- The logical action `Z/2 + (√3/2) X` of the second exchange of a block. -/
noncomputable def nGate : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (1 / 2 : ℂ) • logicalZ + (MagicTwirl.sqrt3 / 2) • logicalX

theorem sqrt3_eq : MagicTwirl.sqrt3 = ((Real.sqrt 3 : ℝ) : ℂ) := rfl

/-- **The first exchange of a block acts as the logical `-Z`** on that block's qubit. -/
theorem permOp_firstSwap_mul_sixEncoder (b : Bool) :
    permOp (firstSwap b) * sixEncoder = sixEncoder * blockGate b (-logicalZ) := by
  refine mul_sixEncoder_of_frame (permOp_mul_frameC one_ne_zero (codeZ_firstSwap b)) ?_
  rintro ⟨a, b'⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b' with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    cases b <;>
    simp [kFirst, blockGate, logicalZ]

/-- **The second exchange of a block acts as `Z/2 + (√3/2) X`** on that block's qubit. -/
theorem permOp_secondSwap_mul_sixEncoder (b : Bool) :
    permOp (secondSwap b) * sixEncoder = sixEncoder * blockGate b nGate := by
  refine mul_sixEncoder_of_frame (permOp_mul_frameC two_ne_zero (codeZ_secondSwap b)) ?_
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := sqrt3_mul_self
  rintro ⟨a, b'⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b' with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    cases b <;>
    simp only [Complex.ofReal_ofNat, Complex.ofReal_one, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
      Int.cast_zero, Int.reduceNeg, Matrix.add_apply, Matrix.smul_apply, Nat.ofNat_nonneg,
      Pi.smul_apply, Real.mul_self_sqrt, add_zero, blockGate, diagonal_apply_eq, diagonal_apply_ne,
      kSecond, kk, kroneckerMap_apply, logicalX, logicalZ, map_apply, mul_neg, mul_one, mul_zero,
      nGate, ne_eq, neg_inj, neg_mul, neg_zero, not_false_eq_true, of_apply, one_apply_eq,
      one_apply_ne, one_div, one_mul, one_ne_zero, rho, rt, smul_eq_mul, smul_of, sqrt3_eq,
      zero_add, zero_mul, zero_ne_one, ↓reduceIte] <;>
    first
    | ring1
    | linear_combination (-1 / 2 : ℂ) * h3

/-- The exchange gate `cos θ - i sin θ P` of an exchange acting as `M` acts as `pulseL M θ`. -/
theorem exchangeGate_mul_sixEncoder {σ : Equiv.Perm (Fin 6)} {M : Matrix Pair Pair ℂ}
    (h : permOp σ * sixEncoder = sixEncoder * M) (θ : ℝ) :
    exchangeGate σ θ * sixEncoder = sixEncoder * pulseL M θ := by
  rw [exchangeGate, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, h, pulseL,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

theorem pulseL_blockGate (b : Bool) (M : Matrix (ZMod 2) (ZMod 2) ℂ) (θ : ℝ) :
    pulseL (blockGate b M) θ = blockGate b (pulseL M θ) := by
  rw [pulseL, pulseL, blockGate_sub, blockGate_smul, blockGate_smul, blockGate_one]

end InBlock

/-! ### A two-body exchange sequence acting as an entangling gate -/

section Conjugated

/-- One factor `F ↦ F + s P_σ F` of a product of exchange gates, over the Gaussian integers. -/
def stepG (σ : Equiv.Perm (Fin 6)) (s : GaussianInt) (F : Six → Pair → GaussianInt) :
    Six → Pair → GaussianInt :=
  fun x ab ↦ F x ab + s * F (x ∘ σ) ab

/-- The integer frame over the Gaussian integers. -/
def codeG : Six → Pair → GaussianInt := fun x ab ↦ (codeZ x ab : GaussianInt)

/-- The Gaussian integer `i`. -/
def iG : GaussianInt := ⟨0, 1⟩

/-- `8 C V` for the frame `V`: the conjugated exchange `C = W P_{(2 5)} W†` applied to the integer
frame, with `W` the product of the three exchange gates `e^{iπ/4 P_{(2 5)}}`,
`e^{-iπ/4 P_{(2 3)}}`, `e^{iπ/4 P_{(4 5)}}`, each scaled by `√2`. -/
def conjG : Six → Pair → GaussianInt :=
  stepG (Equiv.swap 2 5) iG <| stepG (Equiv.swap 2 3) (-iG) <| stepG (Equiv.swap 4 5) iG <|
    (fun F x ab ↦ F (x ∘ Equiv.swap 2 5) ab) <| stepG (Equiv.swap 4 5) (-iG) <|
    stepG (Equiv.swap 2 3) iG <| stepG (Equiv.swap 2 5) (-iG) codeG

/-- The claimed image `V K` of the frame. -/
def rhsG : Six → Pair → GaussianInt := fun x ab ↦
  if ab.1 = 0 then
    if ab.2 = 0 then -8 * codeG x (0, 0) else 8 * codeG x (0, 1)
  else
    if ab.2 = 0 then 4 * codeG x (1, 0) + 4 * iG * codeG x (1, 1)
    else -12 * iG * codeG x (1, 0) - 4 * codeG x (1, 1)

set_option maxRecDepth 10000 in
/-- **The exact computation**, over the Gaussian integers on all `64` configurations. -/
theorem conjG_eq : conjG = rhsG := by
  decide +kernel

/-- A matrix with Gaussian integer entries, as a complex matrix. -/
def toC (F : Six → Pair → GaussianInt) : Matrix Six Pair ℂ :=
  Matrix.of fun x ab ↦ GaussianInt.toComplex (F x ab)

theorem toC_codeG : toC codeG = frameC := by
  ext x ab
  simp [toC, codeG, frameC]

theorem permOp_mul_toC (σ : Equiv.Perm (Fin 6)) (F : Six → Pair → GaussianInt) :
    permOp σ * toC F = toC fun x ab ↦ F (x ∘ σ) ab := by
  ext x ab
  rw [permOp_mul_apply]
  rfl

theorem one_add_smul_permOp_mul_toC (σ : Equiv.Perm (Fin 6)) (s : GaussianInt)
    (F : Six → Pair → GaussianInt) :
    (1 + GaussianInt.toComplex s • permOp σ) * toC F = toC (stepG σ s F) := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, permOp_mul_toC]
  ext x ab
  simp [toC, stepG]

theorem toComplex_iG : GaussianInt.toComplex iG = Complex.I := by
  simp [iG, GaussianInt.toComplex_def']

/-- The exchange gate at `θ = π/4` is `(1 - i P)/√2`. -/
theorem exchangeGate_pi_div_four {ι : Type} [Fintype ι] (σ : Equiv.Perm ι) :
    exchangeGate σ (Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 + GaussianInt.toComplex (-iG) • permOp σ) := by
  rw [exchangeGate, Real.cos_pi_div_four, Real.sin_pi_div_four, map_neg, toComplex_iG, smul_add,
    smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- The exchange gate at `θ = -π/4` is `(1 + i P)/√2`. -/
theorem exchangeGate_neg_pi_div_four {ι : Type} [Fintype ι] (σ : Equiv.Perm ι) :
    exchangeGate σ (-(Real.pi / 4)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 + GaussianInt.toComplex iG • permOp σ) := by
  rw [exchangeGate, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
    toComplex_iG, smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast
  ring

/-- **Exchange gates are inverted by reversing the pulse**:
`e^{-iθ P} e^{iθ P} = 1` for a transposition. -/
theorem exchangeGate_mul_neg {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (θ : ℝ) :
    exchangeGate (Equiv.swap i j) θ * exchangeGate (Equiv.swap i j) (-θ) = 1 := by
  have hP := permOp_swap_mul_self i j
  have key : ∀ a b : ℂ, (a • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) -
      b • permOp (Equiv.swap i j)) * (a • 1 - (-b) • permOp (Equiv.swap i j)) =
        (a * a - b * b) • 1 := by
    intro a b
    rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, hP, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    module
  rw [exchangeGate, exchangeGate, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, key]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hI := Complex.I_sq
  rw [show (Real.cos θ : ℂ) * Real.cos θ - Complex.I * Real.sin θ * (Complex.I * Real.sin θ) = 1 by
    linear_combination (by exact_mod_cast hcs :
      (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1) - (Real.sin θ : ℂ) ^ 2 * hI, one_smul]

/-- The conjugating product `W = e^{iπ/4 P_{(2 5)}} e^{-iπ/4 P_{(2 3)}} e^{iπ/4 P_{(4 5)}}`. -/
noncomputable def conjW : Matrix Six Six ℂ :=
  exchangeGate (Equiv.swap (2 : Fin 6) 5) (-(Real.pi / 4)) *
    exchangeGate (Equiv.swap (2 : Fin 6) 3) (Real.pi / 4) *
    exchangeGate (Equiv.swap (4 : Fin 6) 5) (-(Real.pi / 4))

/-- The inverse `W† = e^{-iπ/4 P_{(4 5)}} e^{iπ/4 P_{(2 3)}} e^{-iπ/4 P_{(2 5)}}`. -/
noncomputable def conjWinv : Matrix Six Six ℂ :=
  exchangeGate (Equiv.swap (4 : Fin 6) 5) (Real.pi / 4) *
    exchangeGate (Equiv.swap (2 : Fin 6) 3) (-(Real.pi / 4)) *
    exchangeGate (Equiv.swap (2 : Fin 6) 5) (Real.pi / 4)

theorem conjW_mul_conjWinv : conjW * conjWinv = 1 := by
  have h1 := exchangeGate_mul_neg (2 : Fin 6) 5 (-(Real.pi / 4))
  have h2 := exchangeGate_mul_neg (2 : Fin 6) 3 (Real.pi / 4)
  have h3 := exchangeGate_mul_neg (4 : Fin 6) 5 (-(Real.pi / 4))
  rw [neg_neg] at h1 h3
  rw [show conjW * conjWinv = exchangeGate (Equiv.swap (2 : Fin 6) 5) (-(Real.pi / 4)) *
      (exchangeGate (Equiv.swap (2 : Fin 6) 3) (Real.pi / 4) *
        (exchangeGate (Equiv.swap (4 : Fin 6) 5) (-(Real.pi / 4)) *
          exchangeGate (Equiv.swap (4 : Fin 6) 5) (Real.pi / 4)) *
        exchangeGate (Equiv.swap (2 : Fin 6) 3) (-(Real.pi / 4))) *
      exchangeGate (Equiv.swap (2 : Fin 6) 5) (Real.pi / 4) by
    simp only [conjW, conjWinv, Matrix.mul_assoc], h3, Matrix.mul_one, h2, Matrix.mul_one, h1]

/-- **The conjugated exchange** `C = W SWAP_{(2 5)} W†`, a product of two-body exchange pulses
(`W` and `W†` are products of three, and `SWAP_{(2 5)} = i e^{-iπ/2 SWAP_{(2 5)}}`). -/
noncomputable def conjSwap : Matrix Six Six ℂ :=
  conjW * permOp (Equiv.swap (2 : Fin 6) 5) * conjWinv

/-- The second block of the frame action of `8 C`. -/
def kB1 (b d : ZMod 2) : ℂ :=
  if b = 0 then (if d = 0 then 4 else -12 * Complex.I) else (if d = 0 then 4 * Complex.I else -4)

/-- The frame action of `8 C`. -/
def frameK : Matrix Pair Pair ℂ := Matrix.of fun i j ↦
  if i.1 = j.1 then (if i.1 = 0 then -8 * logicalZ i.2 j.2 else kB1 i.2 j.2) else 0

theorem toC_rhsG : toC rhsG = frameC * frameK := by
  ext x ⟨a, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two]
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    simp [toC, rhsG, frameK, kB1, logicalZ, frameC, codeG, toComplex_iG, map_ofNat] <;> ring

theorem conjSwap_mul_frameC : conjSwap * frameC = frameC * ((1 / 8 : ℂ) • frameK) := by
  simp only [conjSwap, conjW, conjWinv, exchangeGate_pi_div_four, exchangeGate_neg_pi_div_four,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [← toC_codeG, one_add_smul_permOp_mul_toC, one_add_smul_permOp_mul_toC,
    one_add_smul_permOp_mul_toC, permOp_mul_toC, one_add_smul_permOp_mul_toC,
    one_add_smul_permOp_mul_toC, one_add_smul_permOp_mul_toC]
  rw [show toC (stepG (Equiv.swap 2 5) iG <| stepG (Equiv.swap 2 3) (-iG) <|
    stepG (Equiv.swap 4 5) iG <| (fun F x ab ↦ F (x ∘ Equiv.swap 2 5) ab) <|
    stepG (Equiv.swap 4 5) (-iG) <| stepG (Equiv.swap 2 3) iG <|
    stepG (Equiv.swap 2 5) (-iG) codeG) = toC conjG from rfl, conjG_eq, toC_rhsG]
  have ha : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [toC_codeG]
  congr 1
  linear_combination (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 /
    2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) + 1 / 2 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) + 1 / 4) * ha

/-- The logical Pauli `Y = [[0, -i], [i, 0]]`. -/
def logicalY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I

/-- The action `Z/2 + (√3/2) Y` on the second qubit when the first is `|1⟩`. -/
noncomputable def mGate : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (1 / 2 : ℂ) • logicalZ + (MagicTwirl.sqrt3 / 2) • logicalY

/-- The controlled gate `|0⟩⟨0| ⊗ k 0 + |1⟩⟨1| ⊗ k 1`, controlled by the first encoded qubit. -/
def ctrlGate (k : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix Pair Pair ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then k i.1 i.2 j.2 else 0

/-- **The logical action of the conjugated exchange**: `|0⟩⟨0| ⊗ (-Z) + |1⟩⟨1| ⊗ (Z/2 + (√3/2) Y)`,
an involution whose two branches are reflections about axes at `120°`. -/
noncomputable def entL : Matrix Pair Pair ℂ :=
  ctrlGate fun a ↦ if a = 0 then -logicalZ else mGate

/-- **The conjugated exchange preserves the code and acts on it as `entL`.** -/
theorem conjSwap_mul_sixEncoder : conjSwap * sixEncoder = sixEncoder * entL := by
  refine mul_sixEncoder_of_frame conjSwap_mul_frameC ?_
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := sqrt3_mul_self
  rintro ⟨a, b⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    simp only [Complex.ofReal_ofNat, Complex.ofReal_one, Matrix.add_apply, Matrix.smul_apply,
      Nat.ofNat_nonneg, OfNat.ofNat_ne_zero, Pi.smul_apply, Real.mul_self_sqrt, add_zero, ctrlGate,
      diagonal_apply_eq, diagonal_apply_ne, diagonal_neg, entL, frameK, inv_mul_cancel₀, kB1,
      logicalY, logicalZ, mGate, mul_neg, mul_one, mul_zero, ne_eq, neg_inj, neg_mul, neg_neg,
      neg_zero, not_false_eq_true, of_apply, one_div, one_mul, one_ne_zero, rho, rt, smul_eq_mul,
      smul_of, sqrt3_eq, zero_add, zero_mul, zero_ne_one, ↓reduceIte] <;>
    first
    | ring1
    | linear_combination (-1 / 2 : ℂ) * Complex.I * h3

/-- The seven-pulse two-body exchange sequence
`e^{iπ/4 S₂₅} e^{-iπ/4 S₂₃} e^{iπ/4 S₄₅} e^{-iθ S₂₅} e^{-iπ/4 S₄₅} e^{iπ/4 S₂₃} e^{-iπ/4 S₂₅}`
(`S_{jk}` the exchange of qubits `j, k`), equal to `W e^{-iθ S₂₅} W†`. -/
noncomputable def conjPulse (θ : ℝ) : Matrix Six Six ℂ :=
  conjW * exchangeGate (Equiv.swap (2 : Fin 6) 5) θ * conjWinv

theorem conjPulse_eq (θ : ℝ) :
    conjPulse θ = (Real.cos θ : ℂ) • 1 - (Complex.I * Real.sin θ) • conjSwap := by
  rw [conjPulse, exchangeGate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, conjW_mul_conjWinv, conjSwap]

/-- **The seven-pulse sequence is an encoded two-qubit gate**: it preserves the code and acts on
the two encoded qubits as `cos θ - i sin θ entL = e^{-iθ entL}`. -/
theorem conjPulse_mul_sixEncoder (θ : ℝ) :
    conjPulse θ * sixEncoder = sixEncoder * pulseL entL θ := by
  rw [conjPulse_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    conjSwap_mul_sixEncoder, pulseL, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one]

/-- **The sequence is entangling whenever `sin θ ≠ 0`**: it maps the encoded product state
`(|0⟩ + |1⟩)|0⟩` to an encoded state `V ψ` with `ψ` not a product state. -/
theorem conjPulse_entangles {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ∃ ψ : Pair → ℂ, ¬ IsProductState ψ ∧
      conjPulse θ *ᵥ (sixEncoder *ᵥ (Pi.single (0, 0) 1 + Pi.single (1, 0) 1)) =
        sixEncoder *ᵥ ψ := by
  refine ⟨pulseL entL θ *ᵥ (Pi.single (0, 0) 1 + Pi.single (1, 0) 1), ?_, ?_⟩
  · apply not_isProductState_of_det
    have e : ∀ i, (pulseL entL θ *ᵥ (Pi.single (0, 0) 1 + Pi.single (1, 0) 1)) i =
        pulseL entL θ i (0, 0) + pulseL entL θ i (1, 0) := by
      intro i
      simp [Matrix.mulVec_add, Matrix.mulVec_single]
    have h00 : pulseL entL θ (0, 0) (0, 0) + pulseL entL θ (0, 0) (1, 0) =
        Real.cos θ + Complex.I * Real.sin θ := by
      simp [pulseL, entL, ctrlGate, logicalZ]
    have h01 : pulseL entL θ (0, 1) (0, 0) + pulseL entL θ (0, 1) (1, 0) = 0 := by
      simp [pulseL, entL, ctrlGate, logicalZ]
    have h11 : pulseL entL θ (1, 1) (0, 0) + pulseL entL θ (1, 1) (1, 0) =
        MagicTwirl.sqrt3 / 2 * Real.sin θ := by
      rw [show pulseL entL θ (1, 1) (0, 0) + pulseL entL θ (1, 1) (1, 0) =
          -(Complex.I * Real.sin θ * (MagicTwirl.sqrt3 / 2 * Complex.I)) by
        simp [pulseL, entL, ctrlGate, mGate, logicalZ, logicalY]]
      linear_combination (-(MagicTwirl.sqrt3 / 2 * Real.sin θ)) * Complex.I_sq
    rw [e, e, e, e, h00, h01, h11, zero_mul]
    refine mul_ne_zero ?_ (mul_ne_zero (div_ne_zero sqrt3_ne_zero two_ne_zero) ?_)
    · intro h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.zero_im] at him
      exact hθ (by linarith)
    · exact_mod_cast hθ
  · rw [mulVec_mulVec, conjPulse_mul_sixEncoder, ← mulVec_mulVec]

/-- The input `(|0⟩ + |1⟩)|0⟩` is a product state. -/
theorem isProductState_plus_zero :
    IsProductState (Pi.single ((0, 0) : Pair) 1 + Pi.single (1, 0) 1) := by
  refine ⟨fun _ ↦ 1, Pi.single 0 1, ?_⟩
  intro i j
  rcases Matrix.zmod_two_cases i with rfl | rfl <;>
    rcases Matrix.zmod_two_cases j with rfl | rfl <;>
    simp

end Conjugated

/-! ### Invariance under collective noise -/

section Collective

open DecoherenceFree

/-- The product `|s⟩_{v₀v₁} |s⟩_{v₂v₃} |s⟩_{v₄v₅}` of three singlets on the pairs of qubits
`(v 0, v 1), (v 2, v 3), (v 4, v 5)`. -/
def tripleSinglet (v : Fin 6 → Fin 6) : Six → ℂ :=
  fun x ↦ singlet (x (v 0)) (x (v 1)) * singlet (x (v 2)) (x (v 3)) * singlet (x (v 4)) (x (v 5))

theorem tripleSinglet_id_eq :
    tripleSinglet id =
      prodVec ![ket 0, ket 1, ket 0, ket 1, ket 0, ket 1] -
      prodVec ![ket 0, ket 1, ket 0, ket 1, ket 1, ket 0] -
      prodVec ![ket 0, ket 1, ket 1, ket 0, ket 0, ket 1] +
      prodVec ![ket 0, ket 1, ket 1, ket 0, ket 1, ket 0] -
      prodVec ![ket 1, ket 0, ket 0, ket 1, ket 0, ket 1] +
      prodVec ![ket 1, ket 0, ket 0, ket 1, ket 1, ket 0] +
      prodVec ![ket 1, ket 0, ket 1, ket 0, ket 0, ket 1] -
      prodVec ![ket 1, ket 0, ket 1, ket 0, ket 1, ket 0] := by
  funext x
  simp only [tripleSinglet, singlet, prodVec, Fin.prod_univ_six, Pi.add_apply, Pi.sub_apply, id]
  simp only [Matrix.cons_val]
  ring

/-- `U^{⊗6} |s⟩|s⟩|s⟩ = det(U)³ |s⟩|s⟩|s⟩`. -/
theorem piKron_mulVec_tripleSinglet_id (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix.piKron (fun _ : Fin 6 ↦ U) *ᵥ tripleSinglet id = (U.det ^ 3) • tripleSinglet id := by
  conv_lhs => rw [tripleSinglet_id_eq]
  simp only [mulVec_sub, mulVec_add, piKron_mulVec_prodVec]
  funext y
  simp only [prodVec, Fin.prod_univ_six, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    tripleSinglet, id]
  simp only [Matrix.cons_val, mulVec_ket]
  rw [show U.det ^ 3 * (singlet (y 0) (y 1) * singlet (y 2) (y 3) * singlet (y 4) (y 5)) =
      (U.det * singlet (y 0) (y 1)) * (U.det * singlet (y 2) (y 3)) *
        (U.det * singlet (y 4) (y 5)) by ring,
    ← singlet_det, ← singlet_det, ← singlet_det]
  ring

/-- Every product of three singlets on a pairing of the six qubits is invariant under collective
noise, up to the scalar `det(U)³`. -/
theorem piKron_mulVec_tripleSinglet {v : Fin 6 → Fin 6} (hv : Function.Bijective v)
    (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix.piKron (fun _ : Fin 6 ↦ U) *ᵥ tripleSinglet v = (U.det ^ 3) • tripleSinglet v := by
  have h : tripleSinglet v = fun x ↦ tripleSinglet id (x ∘ Equiv.ofBijective v hv) := rfl
  rw [h, piKron_const_mulVec_perm, piKron_mulVec_tripleSinglet_id]
  rfl

/-- The span of the products of three singlets on pairings of the six qubits. -/
def tripleSpan : Submodule ℂ (Six → ℂ) :=
  Submodule.span ℂ {ψ | ∃ v : Fin 6 → Fin 6, Function.Bijective v ∧ ψ = tripleSinglet v}

theorem piKron_mulVec_of_mem_tripleSpan (U : Matrix (ZMod 2) (ZMod 2) ℂ) {ψ : Six → ℂ}
    (hψ : ψ ∈ tripleSpan) :
    Matrix.piKron (fun _ : Fin 6 ↦ U) *ᵥ ψ = (U.det ^ 3) • ψ := by
  induction hψ using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨v, hv, rfl⟩ := h
    exact piKron_mulVec_tripleSinglet hv U
  | zero => rw [mulVec_zero, smul_zero]
  | add ψ φ _ _ hψ hφ => rw [mulVec_add, hψ, hφ, smul_add]
  | smul c ψ _ hψ => rw [mulVec_smul, hψ, smul_comm]

theorem tripleSinglet_mem {v : Fin 6 → Fin 6} (hv : Function.Bijective v) :
    tripleSinglet v ∈ tripleSpan :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- Every codeword lies in the span of the triple-singlet states. -/
theorem frameC_col_mem (ab : Pair) : (fun x ↦ frameC x ab) ∈ tripleSpan := by
  have t := fun (v : Fin 6 → Fin 6) (hv : Function.Bijective v) ↦ tripleSinglet_mem hv
  rcases Matrix.zmod_two_cases ab.1 with h1 | h1 <;>
    rcases Matrix.zmod_two_cases ab.2 with h2 | h2
  · convert t ![0, 1, 3, 4, 2, 5] (by decide) using 1
    funext x
    simp [frameC, codeZ, h1, h2, singletZ_cast, tripleSinglet]
  · convert add_mem (t ![0, 1, 3, 5, 2, 4] (by decide)) (t ![0, 1, 4, 5, 2, 3] (by decide)) using 1
    funext x
    simp [frameC, codeZ, h1, h2, singletZ_cast, tripleSinglet]
    ring
  · convert add_mem (t ![0, 2, 1, 5, 3, 4] (by decide)) (t ![1, 2, 0, 5, 3, 4] (by decide)) using 1
    funext x
    simp [frameC, codeZ, h1, h2, singletZ_cast, tripleSinglet]
    ring
  · convert add_mem (add_mem (add_mem (t ![0, 2, 3, 5, 1, 4] (by decide))
      (t ![0, 2, 4, 5, 1, 3] (by decide))) (t ![1, 2, 3, 5, 0, 4] (by decide)))
      (t ![1, 2, 4, 5, 0, 3] (by decide)) using 1
    funext x
    simp [frameC, codeZ, h1, h2, singletZ_cast, tripleSinglet]

/-- **The code is a decoherence-free subspace against arbitrary collective noise**: for every
single-qubit operator `U`, `U^{⊗6} V = det(U)³ V`. In particular every collective unitary acts on
the two encoded qubits as a global phase. -/
theorem piKron_mul_sixEncoder (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix.piKron (fun _ : Fin 6 ↦ U) * sixEncoder = (U.det ^ 3) • sixEncoder := by
  have hF : Matrix.piKron (fun _ : Fin 6 ↦ U) * frameC = (U.det ^ 3) • frameC := by
    ext x ab
    have h := congrFun (piKron_mulVec_of_mem_tripleSpan U (frameC_col_mem ab)) x
    simpa [Matrix.mul_apply, mulVec, dotProduct] using h
  rw [sixEncoder_eq, ← Matrix.mul_assoc, hF, Matrix.smul_mul]

end Collective

end ExchangeOnly
