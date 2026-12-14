/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.InputBorn

/-!
# The Steane tower on encoded input states

`FTQCLean.FT.Tower.InputBorn` gives the Clifford circuits of `STower` an arbitrary input density
matrix. This file encodes an input of a circuit `C` into the Steane code block by block and shows
that the fault-tolerant simulation `FT(C)` (`STower.sft`) of `C`, run on the encoded input,
simulates `C` run on the input: Lemma 14.5 and Theorem 14.6 for the Born rule hold for every
input, magic states included, and the tower `C_{k+1} = FT(C_k)` with the input encoded `k` times
satisfies the threshold theorem with no hypothesis on the levels.

## The encoding

A basis state `y` of `FT(C)` is *valid* (`MTower.Valid`) when its ancilla blocks are `0` and each
data block `q` is a Hamming codeword; its logical value (`MTower.lval`) is the vector of the
parities of the data blocks. The encoder `MTower.encM` maps `|z⟩` to the uniform superposition of
the `8 ^ |Q|` valid basis states of logical value `z` (for one block: `|0̄⟩` is the uniform
superposition of the even-weight Hamming codewords, the simplex code, and `|1̄⟩` of the odd ones),
the ancilla blocks in `|0…0⟩`. The encoded input is `MTower.encode ρ = E ρ Eᴴ`.

## The argument

For an admissible character `c` of `FT(C)`, the Heisenberg evolution of the identity through
`FT(C)` lifts that through `C` (`STower.lift_suffixS`): it is the same phase times a Pauli
operator whose `X` and `Z` words are Hamming codewords on the data blocks, with the parities of
the operator of `C`, and `0` on the ancilla blocks. On a valid state such an operator acts as its
logical operator (a codeword shifts a codeword, and the inner product of two Hamming codewords is
the product of their parities, `MTower.dot_eq_of_syn`), so its expectation on the encoded input is
the expectation of the logical operator on the input (`MTower.trace_encode_pmat4`). This replaces
the vacuum expectation `⟨0…0| W |0…0⟩` of `STower.heis_sft`; the rest of the proof of
`STower.bornLaw_sft` (the frame of `FT(C)` decodes to a frame of `C`, `STower.frame_simS`; the
ideal records of `FT(C)` are valid; the decoder is additive on valid records) does not see the
input. Without the input `|0…0⟩` no location needs to act on prepared qubits: the tower does not
turn waits into preparations (`STower.Circuit.fixC`).

## Main statements

* `MTower.trace_encode_pmat4`: the expectation of a lifted operator on an encoded input.
* `MTower.isDensity_encode`: the encoded input of a density matrix is a density matrix.
* `MTower.fhatI_sft` (**the ideal statistics of `FT(C)` on encoded inputs, decoded**).
* `MTower.bornLawI_sft` (**Lemma 14.5 and Theorem 14.6 on any input**): with faults confined to
  `Φ`, the Born-rule outcome distribution of `FT(C)` on the encoded input is that of `C` on the
  input with faults confined to the bad locations of `Φ`.
* `MTower.levelReductionI`, `MTower.towerI`, `MTower.inputI`, `MTower.towerI_statDist_le`
  (**Theorem 14.7 for Clifford circuits on arbitrary inputs**, `p_th = 1 / 327645`, no hypothesis
  on the levels), `MTower.towerI_toleratesRate`.

## Restrictions

* The input is supplied noiselessly in encoded form (encoded `l` times at the level `l`); the
  faults are Pauli faults on the locations. Preparing an encoded magic state fault-tolerantly from
  physical locations is not done here (see `FTQCLean.FT.Tower.MagicTower`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 11.3 (the 7-qubit code and its transversal gates), 13.2 (magic states),
14.2 (Lemma 14.5), 14.4 (Theorem 14.6) and 14.7 (Theorem 14.7, Definition 14.9).
-/

open Matrix Finset

open scoped ComplexOrder

namespace MTower

open CSSTower HTower STower ATower

/-! ### Bits -/

/-- The bit of an element of `F2`. -/
def tb (x : F2) : Bool := decide (x = 1)

@[simp] theorem tb_bf (b : Bool) : tb (bf b) = b := by cases b <;> decide

@[simp] theorem bf_tb (x : F2) : bf (tb x) = x := by revert x; decide

theorem tb_add (x y : F2) : tb (x + y) = (tb x + tb y) := by revert x y; decide

/-! ### The Hamming code -/

theorem eq_of_syn {v : W7} (h : syn v = 0) :
    v = ![v 2 + v 4 + v 6, v 2 + v 5 + v 6, v 2, v 4 + v 5 + v 6, v 4, v 5, v 6] := by
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 : Bool, syn ![a0, a1, a2, a3, a4, a5, a6] = 0 →
      ![a0, a1, a2, a3, a4, a5, a6] =
        ![a2 + a4 + a6, a2 + a5 + a6, a2, a4 + a5 + a6, a4, a5, a6] := by decide
  have e := eta7 v
  have h' : syn ![v 0, v 1, v 2, v 3, v 4, v 5, v 6] = 0 := e ▸ h
  have k := key _ _ _ _ _ _ _ h'
  rw [← e] at k
  exact k

/-- **The inner product of two Hamming codewords is the product of their parities.** -/
theorem dot_eq_of_syn {v y : W7} (hv : syn v = 0) (hy : syn y = 0) :
    v ⬝ᵥ y = (par v && par y) := by
  have key : ∀ a2 a4 a5 a6 b2 b4 b5 b6 : Bool,
      (![a2 + a4 + a6, a2 + a5 + a6, a2, a4 + a5 + a6, a4, a5, a6] : W7) ⬝ᵥ
        ![b2 + b4 + b6, b2 + b5 + b6, b2, b4 + b5 + b6, b4, b5, b6] =
      (par ![a2 + a4 + a6, a2 + a5 + a6, a2, a4 + a5 + a6, a4, a5, a6] &&
        par ![b2 + b4 + b6, b2 + b5 + b6, b2, b4 + b5 + b6, b4, b5, b6]) := by decide
  rw [eq_of_syn hv, eq_of_syn hy]
  exact key _ _ _ _ _ _ _ _

/-- **Eight Hamming codewords of each parity.** -/
theorem card_codewords (b : F2) :
    Fintype.card {w : W7 // syn w = 0 ∧ bf (par w) = b} = 8 := by
  revert b; decide

/-! ### The encoder -/

section Encode

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)}

/-- The word of the data block `q` of a basis state of `FT(C)`. -/
def blk (y : FQ P → F2) (q : Q) : W7 := fun i => tb (y (Sum.inl q, i))

/-- **A valid basis state**: the ancilla blocks are `0` and every data block is a Hamming
codeword. -/
def Valid (y : FQ P → F2) : Prop :=
  (∀ b i, y (Sum.inr b, i) = 0) ∧ ∀ q, syn (blk y q) = 0

instance (y : FQ P → F2) : Decidable (Valid y) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The logical value of a basis state**: the parities of its data blocks. -/
def lval (y : FQ P → F2) : Q → F2 := fun q => bf (par (blk y q))

/-- The normalization `8 ^ (-|Q| / 2)` of the encoder. -/
noncomputable def nrm (Q : Type) [Fintype Q] : ℝ := (Real.sqrt 8)⁻¹ ^ Fintype.card Q

variable (P) in
/-- **The encoder of the Steane code**, block by block: `|z⟩` goes to the uniform superposition
of the valid basis states of logical value `z`. -/
noncomputable def encM : Matrix (FQ P → F2) (Q → F2) ℂ := fun y z =>
  if Valid y ∧ lval y = z then (nrm Q : ℂ) else 0

variable (P) in
/-- **The encoded input** `E ρ Eᴴ`. -/
noncomputable def encode (ρ : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (FQ P → F2) (FQ P → F2) ℂ :=
  encM P * ρ * (encM P)ᴴ

theorem encM_mul (M : Matrix (Q → F2) (Q → F2) ℂ) (y : FQ P → F2) (z : Q → F2) :
    (encM P * M) y z = if Valid y then (nrm Q : ℂ) * M (lval y) z else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : Valid y
  · rw [Finset.sum_eq_single (lval y) (fun b _ hb => by simp [encM, Ne.symm hb]) (by simp)]
    simp [encM, hy]
  · simp [encM, hy]

theorem mul_encMH (N : Matrix (FQ P → F2) (Q → F2) ℂ) (y y' : FQ P → F2) :
    (N * (encM P)ᴴ) y y' = if Valid y' then N y (lval y') * (nrm Q : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : Valid y'
  · rw [Finset.sum_eq_single (lval y') (fun b _ hb => by simp [encM, Ne.symm hb]) (by simp)]
    simp [encM, hy]
  · simp [encM, hy]

theorem encode_apply (ρ : Matrix (Q → F2) (Q → F2) ℂ) (y y' : FQ P → F2) :
    encode P ρ y y' = if Valid y ∧ Valid y' then
      ((nrm Q ^ 2 : ℝ) : ℂ) * ρ (lval y) (lval y') else 0 := by
  rw [encode, mul_encMH, encM_mul]
  by_cases hy : Valid y <;> by_cases hy' : Valid y' <;> simp [hy, hy']
  ring

/-- The valid basis states of a given logical value, block by block. -/
def fibEquiv (z : Q → F2) :
    {y : FQ P → F2 // Valid y ∧ lval y = z} ≃ ∀ q, {w : W7 // syn w = 0 ∧ bf (par w) = z q} where
  toFun y q := ⟨blk y.val q, y.property.1.2 q, congrFun y.property.2 q⟩
  invFun f := ⟨fun p => Sum.elim (fun q => bf ((f q).val p.2)) (fun _ => 0) p.1,
    ⟨fun _ _ => rfl, fun q => by
      have e : blk (P := P) (fun p => Sum.elim (fun q => bf ((f q).val p.2)) (fun _ => 0) p.1) q =
          (f q).val := funext fun i => tb_bf _
      rw [e]; exact (f q).property.1⟩, funext fun q => by
      have e : blk (P := P) (fun p => Sum.elim (fun q => bf ((f q).val p.2)) (fun _ => 0) p.1) q =
          (f q).val := funext fun i => tb_bf _
      rw [lval, e]; exact (f q).property.2⟩
  left_inv y := Subtype.ext (funext fun p => by
    obtain ⟨b, i⟩ := p
    rcases b with q | b
    · exact bf_tb _
    · exact (y.property.1.1 b i).symm)
  right_inv f := funext fun q => Subtype.ext (funext fun i => tb_bf _)

/-- **`8 ^ |Q|` valid basis states of each logical value.** -/
theorem card_fiber (z : Q → F2) :
    (Finset.univ.filter fun y : FQ P → F2 => Valid y ∧ lval y = z).card = 8 ^ Fintype.card Q := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fibEquiv z), Fintype.card_pi]
  simp [card_codewords]

/-- **Summing over the valid basis states** sums over the logical values, `8 ^ |Q|` times. -/
theorem sum_valid (g : (Q → F2) → ℂ) :
    ∑ y : FQ P → F2, (if Valid y then g (lval y) else 0) = 8 ^ Fintype.card Q * ∑ z, g z := by
  have e : ∀ y : FQ P → F2, (if Valid y then g (lval y) else 0) =
      ∑ z, if Valid y ∧ lval y = z then g z else 0 := by
    intro y
    by_cases hy : Valid y
    · rw [Finset.sum_eq_single (lval y) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [hy]
    · simp [hy]
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_fiber, nsmul_eq_mul]
  push_cast
  rfl

omit [DecidableEq Q] in
theorem nrm_sq_mul : ((nrm Q ^ 2 : ℝ) : ℂ) * 8 ^ Fintype.card Q = 1 := by
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h : nrm Q ^ 2 * 8 ^ Fintype.card Q = 1 := by
    rw [nrm, ← pow_mul, mul_comm (Fintype.card Q), pow_mul, inv_pow, h8, ← mul_pow,
      inv_mul_cancel₀ (by norm_num : (8 : ℝ) ≠ 0), one_pow]
  exact_mod_cast h

/-- **The trace against a Pauli operator** `X^a Z^b`. -/
theorem trace_mul_pmat {n : Type} [Fintype n] [DecidableEq n] (M : Matrix (n → F2) (n → F2) ℂ)
    (a b : n → F2) : trace (M * pmat a b) = ∑ s, M s (s + a) * sg (b ⬝ᵥ s) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_eq_single (s + a) (fun t _ ht => by rw [pmat_apply, ite_eq_right_iff.mpr
      fun h => absurd h ht, mul_zero]) (by simp), pmat_apply, ite_eq_left_iff.mpr fun h =>
      absurd rfl h]

section Lift

variable {u v : Q → Bool} {U V : FQ P → Bool}

omit [Fintype Q] [Fintype L] in
theorem blk_add (y : FQ P → F2) (q : Q) :
    blk (y + toF U) q = blk y q + getU ((false, U, V) : HV (FQ P)) (Sum.inl q) := by
  funext i
  simp only [blk, Pi.add_apply, toF_apply, tb_add, tb_bf, getU]

omit [Fintype Q] [Fintype L] in
theorem valid_add (hL : LiftS (P := P) (false, u, v) (false, U, V)) (y : FQ P → F2) :
    Valid (y + toF U) ↔ Valid y := by
  have hs : ∀ q, syn (blk (y + toF U) q) = syn (blk y q) := fun q => by
    rw [blk_add (V := V), syn_add, (hL.2.1 q).1, add_zero]
  have ha : ∀ b i, (y + toF U) (Sum.inr b, i) = y (Sum.inr b, i) := fun b i => by
    have hU : U (Sum.inr b, i) = false := (hL.2.2 b i).1
    simp [hU]
  simp only [Valid, hs, ha]

omit [Fintype Q] [Fintype L] in
theorem lval_add (hL : LiftS (P := P) (false, u, v) (false, U, V)) (y : FQ P → F2) :
    lval (y + toF U) = lval y + toF u := by
  funext q
  simp only [lval, blk_add (V := V), par_add, (hL.2.1 q).2.1, bf_add, Pi.add_apply, toF_apply]

theorem dot_lval (hL : LiftS (P := P) (false, u, v) (false, U, V)) {y : FQ P → F2}
    (hy : Valid y) : toF V ⬝ᵥ y = toF v ⬝ᵥ lval y := by
  have hb : ∀ q, ∑ i : Fin 7, toF V (Sum.inl q, i) * y (Sum.inl q, i) = toF v q * lval y q := by
    intro q
    have e : ∑ i : Fin 7, toF V (Sum.inl q, i) * y (Sum.inl q, i) =
        toF (getV ((false, U, V) : HV (FQ P)) (Sum.inl q)) ⬝ᵥ toF (blk y q) := by
      simp only [dotProduct, toF_apply, blk, bf_tb, getV]
    rw [e, ← bf_dot, dot_eq_of_syn (hL.2.1 q).2.2.1 (hy.2 q), (hL.2.1 q).2.2.2, bf_and]
    rfl
  rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h0 : ∑ b, ∑ i : Fin 7, toF V (Sum.inr b, i) * y (Sum.inr b, i) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ => by
      have hV : V (Sum.inr b, i) = false := (hL.2.2 b i).2
      simp [hV]
  rw [h0, add_zero, dotProduct]
  exact Finset.sum_congr rfl fun q _ => hb q

/-- **The expectation of a lifted Pauli operator on an encoded input** is that of the logical
Pauli operator on the input. -/
theorem trace_encode_pmat (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (hL : LiftS (P := P) (false, u, v) (false, U, V)) :
    trace (encode P ρ * pmat (toF U) (toF V)) = trace (ρ * pmat (toF u) (toF v)) := by
  rw [trace_mul_pmat, trace_mul_pmat]
  have e : ∀ y : FQ P → F2, encode P ρ y (y + toF U) * sg (toF V ⬝ᵥ y) =
      if Valid y then ((nrm Q ^ 2 : ℝ) : ℂ) *
        (ρ (lval y) (lval y + toF u) * sg (toF v ⬝ᵥ lval y)) else 0 := by
    intro y
    rw [encode_apply]
    by_cases hy : Valid y
    · have hy' : Valid (y + toF U) := (valid_add hL y).mpr hy
      simp only [hy, hy', and_self, ↓reduceIte, lval_add hL, dot_lval hL hy, mul_assoc]
    · simp [hy]
  simp only [e]
  rw [sum_valid (fun z => ((nrm Q ^ 2 : ℝ) : ℂ) * (ρ z (z + toF u) * sg (toF v ⬝ᵥ z))),
    ← Finset.mul_sum, ← mul_assoc, mul_comm (8 ^ Fintype.card Q : ℂ), nrm_sq_mul, one_mul]

end Lift

/-- **The expectation of a lifted operator with phase on an encoded input** (the lift of
`STower.Lift4`). -/
theorem trace_encode_pmat4 (ρ : Matrix (Q → F2) (Q → F2) ℂ) {w : PV Q} {x : PV (FQ P)}
    (h : Lift4 (P := P) w x) : trace (encode P ρ * pmat4 x) = trace (ρ * pmat4 w) := by
  rw [pmat4_eq, pmat4_eq, h.1, hmat, hmat, bf_false, sg_zero, one_smul, one_smul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_encode_pmat ρ h.2]

theorem trace_encode (ρ : Matrix (Q → F2) (Q → F2) ℂ) : trace (encode P ρ) = trace ρ := by
  have h := trace_encode_pmat4 (P := P) ρ lift4_one
  rwa [pmat4_zero, pmat4_zero, Matrix.mul_one, Matrix.mul_one] at h

/-- **The encoded input of a density matrix is a density matrix.** -/
theorem isDensity_encode {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : IsDensity ρ) :
    IsDensity (encode P ρ) where
  psd := hρ.psd.mul_mul_conjTranspose_same (encM P)
  trace_eq := by rw [trace_encode, hρ.trace_eq]

end Encode

/-! ### The ideal statistics of `FT(C)` on encoded inputs -/

section Ideal

variable {Out : Type}

/-- **The encoded input of `FT(C)`**: the input of `C` encoded block by block. -/
noncomputable def encIn (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ :=
  encode C.prog ρ

theorem isDensity_encIn (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) : IsDensity (encIn C ρ) :=
  isDensity_encode hρ

theorem prepFirstS_univ {Q L : Type} : ∀ P : List (L × Op Q), PrepFirstS (Set.univ : Set Q) P
  | [] => trivial
  | (l, op) :: P => by
    cases op with
    | prep q =>
      change PrepFirstS (insert q Set.univ) P
      rw [Set.insert_eq_of_mem (Set.mem_univ q)]
      exact prepFirstS_univ P
    | cnot a b h => exact ⟨Set.mem_univ _, Set.mem_univ _, prepFirstS_univ P⟩
    | meas q => exact ⟨Set.mem_univ _, prepFirstS_univ P⟩
    | wait q => exact ⟨Set.mem_univ _, prepFirstS_univ P⟩

/-- **The ideal simulation in the Heisenberg picture, on an encoded input**: for every admissible
character `c` of the records of `FT(C)`, the expectation on the encoded input of the Heisenberg
evolution of the identity through `FT(C)` is the expectation on the input of that through `C`
with the decoded character. No location needs to act on prepared qubits. -/
theorem heisI_sft (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (c : (sft C).L → Bool) (hc : Adm C.prog c) :
    trace (encIn C ρ * pmatO ((sft C).heis 0 c)) =
      trace (ρ * pmatO (C.heis 0 (aOf C.prog c))) := by
  obtain ⟨L1, -, -⟩ := lift_suffixS C.nodup C.basis C.had C.ph C.dg c hc C.prog [] Set.univ rfl
    (prepFirstS_univ _)
  change trace (encode C.prog ρ * pmatO (sback (ftBasis C.prog C.basis false)
    (ftHad C.prog C.had) (ftHad C.prog C.ph) (ftDg C.prog C.dg) c 0
      (C.prog.flatMap (blockProg C.prog)) (some (0, 0, 0)))) =
    trace (ρ * pmatO (sback C.basis C.had C.ph C.dg (aOf C.prog c) 0 C.prog (some (0, 0, 0))))
  generalize sback C.basis C.had C.ph C.dg (aOf C.prog c) 0 C.prog (some (0, 0, 0)) = W at L1 ⊢
  generalize sback (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph)
    (ftDg C.prog C.dg) c 0 (C.prog.flatMap (blockProg C.prog)) (some (0, 0, 0)) = X at L1 ⊢
  rcases W with _ | w <;> rcases X with _ | x
  · simp [pmatO]
  · exact L1.elim
  · exact L1.elim
  · exact trace_encode_pmat4 ρ L1

/-- **The ideal statistics of `FT(C)` on an encoded input, decoded**: the Fourier transform of
the ideal record distribution of `FT(C)` on the encoded input at an admissible character is that
of `C` on the input at the decoded character. -/
theorem fhatI_sft (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (c : (sft C).L → Bool) (hc : Adm C.prog c) :
    fhat (recDistI (sft C) (encIn C ρ) 0) c = fhat (recDistI C ρ 0) (aOf C.prog c) := by
  rw [fourier_recDistI, fourier_recDistI, heisI_sft C ρ c hc]

/-- An admissible character with decoded character `0` vanishes on every ideal record of
`FT(C)` on an encoded input. -/
theorem dot_of_supportI (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) (c : (sft C).L → Bool) (hc : Adm C.prog c)
    (ha : aOf C.prog c = fun _ => false) (r : (sft C).L → Bool)
    (hr : recDistI (sft C) (encIn C ρ) 0 r ≠ 0) : c ⬝ᵥ r = false := by
  have h1 := fhatI_sft C ρ c hc
  rw [ha] at h1
  have h2 : fhat (recDistI C ρ 0) (fun _ => false) = 1 := by
    rw [← sum_recDistI_eq_one C hρ 0]
    simp [fhat, chiR]
  have hρ' := isDensity_encIn C hρ
  have hsum : ∑ r', recDistI (sft C) (encIn C ρ) 0 r' * (1 - chiR c r') = 0 := by
    have := sum_recDistI_eq_one (sft C) hρ' 0
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, ← fhat, h1, h2, sub_self]
  have hnn : ∀ r', 0 ≤ recDistI (sft C) (encIn C ρ) 0 r' * (1 - chiR c r') := by
    intro r'
    refine mul_nonneg (recDistI_nonneg (sft C) hρ'.psd 0 r') ?_
    rcases chiR_pm c r' with h | h <;> rw [h] <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hnn r').mp hsum r (Finset.mem_univ r)
  have hchi : chiR c r = 1 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hr
    · linarith
  exact (chiR_eq_one_iff c r).mp hchi

/-- **The ideal records of `FT(C)` on an encoded input are valid.** -/
theorem good_of_supportI (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) (r : (sft C).L → Bool)
    (hr : recDistI (sft C) (encIn C ρ) 0 r ≠ 0) : GoodRec C.prog r := by
  have d := dot_of_supportI C hρ
  refine ⟨fun l => ⟨?_, fun j => ⟨?_, ?_⟩⟩, fun k h => ⟨?_, fun j => ⟨?_, ?_⟩⟩⟩
  · refine (syn_iff_rows _).mpr fun k => ?_
    have := d _ (adm_chkG l (syn_rowW k) (par_rowW k)).1 (adm_chkG l (syn_rowW k) (par_rowW k)).2
      r hr
    exact (chkG_dot _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k => ?_
    have := d _ (adm_chkGP l j (syn_rowW k)).1 (adm_chkGP l j (syn_rowW k)).2 r hr
    exact (chkGP_dot _ _ _ _).symm.trans this
  · rw [par_eq_ones]
    have := d _ (adm_chkGP l j syn_ones).1 (adm_chkGP l j syn_ones).2 r hr
    exact (chkGP_dot _ _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k' => ?_
    have := d _ (adm_chkE k h ⟨syn_rowW k', par_rowW k'⟩).1
      (adm_chkE k h ⟨syn_rowW k', par_rowW k'⟩).2 r hr
    exact (chkE_dot _ _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k' => ?_
    have := d _ (adm_chkEP k h j (syn_rowW k')).1 (adm_chkEP k h j (syn_rowW k')).2 r hr
    exact (chkEP_dot _ _ _ _ _).symm.trans this
  · rw [par_eq_ones]
    have := d _ (adm_chkEP k h j syn_ones).1 (adm_chkEP k h j syn_ones).2 r hr
    exact (chkEP_dot _ _ _ _ _).symm.trans this


end Ideal

/-! ### The simulation theorem on encoded inputs -/

section Main

variable {Out : Type}

/-- **The decoded ideal records of `FT(C)` on the encoded input have the ideal record
distribution of `C` on the input.** -/
theorem pushI_sft (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    (fun m => ∑ r, if tm C.prog r = m then recDistI (sft C) (encIn C ρ) 0 r else 0) =
      recDistI C ρ 0 := by
  refine eq_of_fhat_eq fun a => ?_
  have e1 : fhat (fun m => ∑ r, if tm C.prog r = m then recDistI (sft C) (encIn C ρ) 0 r
      else 0) a = fhat (recDistI (sft C) (encIn C ρ) 0) (cOf C.prog a) := by
    simp only [fhat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (tm C.prog r)]
    · simp only [↓reduceIte]
      congr 1
      exact chiR_tm a r
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  rw [e1, fhatI_sft C ρ _ (adm_cOf a).1, (adm_cOf a).2]
  exact fhat_maskI C ρ 0 fun x hx hm => by
    rw [isMeasAt_of_mem C.nodup (l := x.1) (op := x.2) hx, hm, Bool.and_true]

/-- **Trivial faults at the good locations can be removed**, on any input. -/
theorem exists_confinedI (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (B : Finset C.L) (G : C.L → Fault)
    (hG : ∀ x ∈ C.prog, x.1 ∉ B → ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b) :
    ∃ G' : C.L → Fault, (∀ l, l ∉ B → G' l = 0) ∧ recDistI C ρ G' = recDistI C ρ G := by
  have hx : ∀ l, ∃ op, (l, op) ∈ C.prog := fun l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete l)
    exact ⟨x.2, hx⟩
  choose op hop using hx
  have hop' : ∀ y ∈ C.prog, op y.1 = y.2 := fun y hy =>
    congrArg Prod.snd (List.inj_on_of_nodup_map C.nodup (hop y.1) hy rfl)
  have hb : ∀ l, l ∉ B → ∃ b, G l = gaugeF (C.basis l) (op l) b := fun l hl =>
    hG (l, op l) (hop l) hl
  choose! b hb using hb
  refine ⟨fun l => if l ∈ B then G l else 0, fun l hl => by simp [hl], ?_⟩
  have e : G = fun l => (if l ∈ B then G l else 0) +
      gaugeF (C.basis l) (op l) (if l ∈ B then false else b l) := by
    funext l
    by_cases hl : l ∈ B
    · simp [hl, gaugeF_false]
    · simp [hl, ← hb l hl]
  have h := recDistI_gauge C ρ (fun l => if l ∈ B then G l else 0)
    (fun l => if l ∈ B then false else b l) op hop'
  rw [← e] at h
  exact h.symm

variable [DecidableEq Out]

/-- **The simulation theorem on encoded inputs** (Lemma 14.5 and Theorem 14.6 for the Born
rule, any input): with Pauli faults `F` confined to `Φ`, the Born-rule outcome distribution of
`FT(C)` on the encoded input is that of `C` on the input with Pauli faults confined to the bad
locations of `Φ`. No location needs to act on prepared qubits. -/
theorem bornLawI_sft (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {Φ : Finset (sft C).L} {F : (sft C).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badX C.nodup Φ → G l = 0) ∧
      bornLawI C ρ G = bornLawI (sft C) (encIn C ρ) F := by
  obtain ⟨G, hG, hfr⟩ := frame_simS C hF
  obtain ⟨G', hG', hd⟩ := exists_confinedI C ρ _ G hG
  refine ⟨G', hG', funext fun x => ?_⟩
  rw [bornLawI_eq, bornLawI_eq, hd, recDistI_shift (sft C) _ F, recDistI_shift C ρ G]
  set φ := (sft C).frec F
  set R : (C.L → Bool) → Prop := fun m => C.readout (m + C.frec G) = x
  have step1 : ∑ r, (if (sft C).readout r = x then recDistI (sft C) (encIn C ρ) 0 (r + φ)
      else 0) = ∑ r', if R (tm C.prog r') then recDistI (sft C) (encIn C ρ) 0 r' else 0 := by
    refine (Equiv.sum_comp (Equiv.addRight φ) _).symm.trans (Finset.sum_congr rfl fun r' _ => ?_)
    simp only [Equiv.coe_addRight]
    rw [add_assoc, bvec_add_self, add_zero]
    by_cases h0 : recDistI (sft C) (encIn C ρ) 0 r' = 0
    · simp [h0]
    · have hg := good_of_supportI C hρ r' h0
      have hr : (sft C).readout (r' + φ) = C.readout (tm C.prog r' + C.frec G) := by
        rw [sft_readout, add_comm]
        refine congrArg C.readout ((decRecS_add C.had C.ph C.basis φ r' hg).trans ?_)
        rw [← hfr, decRecS_good C.nodup _ _ _ hg, add_comm]
      simp only [hr, R]
  have step2 : ∑ r', (if R (tm C.prog r') then recDistI (sft C) (encIn C ρ) 0 r' else 0) =
      ∑ m, if R m then ∑ r', (if tm C.prog r' = m then recDistI (sft C) (encIn C ρ) 0 r'
        else 0) else 0 := by
    have e : ∀ m, (if R m then ∑ r', (if tm C.prog r' = m then
        recDistI (sft C) (encIn C ρ) 0 r' else 0) else 0) =
        ∑ r', if tm C.prog r' = m then (if R (tm C.prog r') then
          recDistI (sft C) (encIn C ρ) 0 r' else 0) else 0 := by
      intro m
      split_ifs with hR
      · refine Finset.sum_congr rfl fun r' _ => ?_
        split_ifs <;> simp_all
      · symm
        refine Finset.sum_eq_zero fun r' _ => ?_
        split_ifs <;> simp_all
    simp only [e]
    rw [Finset.sum_comm]
    simp
  have step3 : ∑ m, (if R m then recDistI C ρ 0 m else 0) =
      ∑ r, if C.readout r = x then recDistI C ρ 0 (r + C.frec G) else 0 := by
    refine ((Equiv.sum_comp (Equiv.addRight (C.frec G)) _).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_)).symm
    simp only [Equiv.coe_addRight, R, add_assoc, bvec_add_self, add_zero]
  have hp : ∀ m, ∑ r', (if tm C.prog r' = m then recDistI (sft C) (encIn C ρ) 0 r'
      else 0) = recDistI C ρ 0 m := fun m => congrFun (pushI_sft C ρ) m
  rw [step1, step2]
  simp only [hp]
  exact step3.symm

end Main

/-! ### The tower on encoded inputs -/

section TowerSec

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Level reduction on encoded inputs** (Theorem 14.6 in the Born-rule semantics, any input):
`FT(D)` on the encoded input and `D` on the input form a `LevelReduction`, with the bad locations
and the malignant sets of `CSSTower.levelReduction`. No hypothesis on `D`. -/
noncomputable def levelReductionI (D : STower.Circuit Out) {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hρ : IsDensity ρ) :
    LevelReduction (inoisy (sft D) (encIn D ρ) (isDensity_encIn D hρ)) (inoisy D ρ hρ) where
  bad Φ := badX D.nodup Φ
  malignant := (CSSTower.levelReduction false D.toHCircuit.toCircuit).malignant
  sim {Φ} F := by
    obtain ⟨G, hG, h⟩ := bornLawI_sft D hρ (Φ := Φ) F.property
    exact ⟨⟨G, hG⟩, h⟩
  exists_disjoint_witness :=
    (CSSTower.levelReduction false D.toHCircuit.toCircuit).exists_disjoint_witness

omit [Fintype Out] [DecidableEq Out] in
/-- **The tower on encoded inputs**: `C_0 = C` and `C_{k+1} = FT(C_k)` (no wait is turned into a
preparation: the qubits that are not prepared carry the input). -/
noncomputable def towerI (C : STower.Circuit Out) : ℕ → STower.Circuit Out
  | 0 => C
  | k + 1 => sft (towerI C k)

omit [Fintype Out] [DecidableEq Out] in
/-- **The input of the level `k`**: the input of `C` encoded `k` times. -/
noncomputable def inputI (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    (k : ℕ) → Matrix ((towerI C k).Q → F2) ((towerI C k).Q → F2) ℂ
  | 0 => ρ
  | k + 1 => encIn (towerI C k) (inputI C ρ k)

omit [Fintype Out] [DecidableEq Out] in
theorem isDensity_inputI (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) : ∀ k, IsDensity (inputI C ρ k)
  | 0 => hρ
  | k + 1 => isDensity_encIn (towerI C k) (isDensity_inputI C hρ k)

omit [Fintype Out] [DecidableEq Out] in
/-- **The overhead of the tower**: at most `450 ^ l` times the locations of `C`. -/
theorem card_towerI_le (C : STower.Circuit Out) (l : ℕ) :
    Fintype.card (towerI C l).L ≤ 450 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (towerI C k).L)
    (fun k => card_sft_le (towerI C k)) l

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for Clifford circuits on arbitrary input states, unconditionally.** Let `C` be
a circuit of preparations, `CNOT`s, Hadamard and phase gates, waits and measurements in the `Z`
or `X` basis, with `T` locations, run on an input density matrix `ρ` (for example magic states on
some qubits), and `0 ≤ p ≤ p_th = 1 / 327645`. Under every adversarial local stochastic noise of
rate at most `p` (Pauli faults) on the level `l` of the tower, run on the input encoded `l` times
in the Steane code, the Born-rule outcome distribution is within
`T * p_th * (p / p_th) ^ (2 ^ l)` of the outcome distribution of the ideal circuit `C` on `ρ`.
No hypothesis on the levels, and none on where `C` prepares its qubits. -/
theorem towerI_statDist_le (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (inoisy (towerI C l) (inputI C ρ l) (isDensity_inputI C hρ l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (bornLawI C ρ 0) ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (towerI C k).L) (A := 810)
    (fun k => inoisy (towerI C k) (inputI C ρ k) (isDensity_inputI C hρ k))
    (fun k => levelReductionI (towerI C k) (isDensity_inputI C hρ k)) one_ne_zero
    (by norm_num)
    (fun k j => (wir (towerI C k).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (towerI C k).toHCircuit.toCircuit j _) hp0 hp l ν hν

/-- **Theorem 10.4 for Clifford circuits on arbitrary input states**: every rate below
`p_th = 1 / 327645` is tolerated by the tower with encoded inputs. -/
theorem towerI_toleratesRate (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (towerI C k).L) I
      (fun k => inoisy (towerI C k) (inputI C ρ k) (isDensity_inputI C hρ k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (towerI C k).L) (A := 810) (I := I)
    (fun k => inoisy (towerI C k) (inputI C ρ k) (isDensity_inputI C hρ k))
    (fun k => levelReductionI (towerI C k) (isDensity_inputI C hρ k)) one_ne_zero
    (by norm_num)
    (fun k j => (wir (towerI C k).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (towerI C k).toHCircuit.toCircuit j _) hp0 hp

end TowerSec

end MTower
