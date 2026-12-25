/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Codes.Quantum.Small
import FTQCLean.FT.Location.Basic
import FTQCLean.FT.Threshold.StarCorrect
import FTQCLean.Quantum.Channel.Noise
import FTQCLean.Quantum.Register.Support

/-!
# Destructive logical Z measurement of the Steane code

Gottesman, *Surviving as a Quantum Computer in a Classical World* (March 2026),
Theorem 11.6 and the destructive readout in the proof of Theorem 12.5.
The gadget measures seven qubits in parallel in the computational basis, subtracts the Hamming
syndrome estimate from the record and returns its parity. It has no ancilla or acceptance test.
The classical processing is perfect.

For a fixed branch the row at the observed bit of a local two-by-two matrix is its physical
measurement bra. A faulty location admits any complex row, including a flipped readout or a
coherent linear combination. A good location contributes its ideal bra up to a scalar.
A preceding physical error may act on a specified set of input wires. The sum of its support
budget and the number of faulty readouts is at most one.

`branch_correct` identifies the complete row on the encoded logical qubit, retaining the
branch amplitude. `jointBranch_starCorrect` permits an arbitrary joint operator on one measured
wire and a persistent environment. `corrected_effect` sums the physical measurement effects for
any complete finite Kraus family obeying the budget. `singleFault_effect` derives this
completeness on the seven wires from trace preservation on the one faulty wire. The preceding
ancilla preparation, transversal coupling and rectangle reduction remain open.
-/

open Matrix Finset

namespace Steane713.Readout

abbrev Word := Fin 7 → F2
abbrev LocalOp := Matrix F2 F2 ℂ

/-- The classical correction applied to the seven reported bits. -/
def correct (m : Word) : Word := m - Hamming743.decoder (Hamming743.checkMatrix *ᵥ m)

/-- The logical Z bit, read from the corrected record. -/
def decode (m : Word) : F2 := (1 : Word) ⬝ᵥ correct m

/-- The all-zero and all-one representatives of the two logical cosets. -/
def rep (b : F2) : Word := fun _ => b

private theorem rep_mem (b : F2) : rep b ∈ Hamming743.code := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · exact Hamming743.code.zero_mem
  · exact Steane713.ones_mem_hamming

private theorem parity_rep (b : F2) : (1 : Word) ⬝ᵥ rep b = b := by
  revert b
  decide

private theorem correct_eq {m x : Word} (hx : x ∈ Hamming743.code)
    (he : hammingNorm (m - x) ≤ 1) : correct m = x := by
  have h := Hamming743.isSyndromeDecoder_decoder.sub_apply_mulVec_add hx
    (show m - x ∈ {e : Word | hammingNorm e ≤ 1} from he)
  simpa [correct, add_sub_cancel] using h

private theorem word_mem_of_coset {x : Word} {b : F2} (hx : x - rep b ∈ css.C_X) :
    x ∈ Hamming743.code := by
  change x - rep b ∈ Hamming743.code.dual at hx
  have hsub : x - rep b ∈ Hamming743.code := by
    simpa only [LinearCode.dual_dual] using Steane713.isWeaklySelfDual_dual hx
  simpa using Hamming743.code.add_mem hsub (rep_mem b)

/-- Any record at distance at most one from the support of the logical ket decodes to its bit. -/
theorem decode_of_coset {m x : Word} {b : F2} (hx : x - rep b ∈ css.C_X)
    (he : hammingNorm (m - x) ≤ 1) : decode m = b := by
  have hp := LinearCode.mem_dual.mp (show x - rep b ∈ Hamming743.code.dual from hx)
    1 Steane713.ones_mem_hamming
  rw [dotProduct_sub, sub_eq_zero, parity_rep] at hp
  simpa [decode, correct_eq (word_mem_of_coset hx) he] using hp

/-- The normalized CSS coset encoder in the logical Z basis. -/
noncomputable def encode : Matrix Word F2 ℂ :=
  of fun x b => ((Real.sqrt 8 : ℂ)⁻¹) * css.cosetState (rep b) x

private theorem card_X : Nat.card css.C_X = 8 := by
  change Nat.card Hamming743.code.dual = 8
  rw [Module.natCard_eq_pow_finrank (K := F2), Hamming743.hasParams_dual.finrank_eq]
  rw [Nat.card_eq_fintype_card, ZMod.card]
  decide

private theorem rep_sub_notMem {a b : F2} (hab : a ≠ b) : rep a - rep b ∉ css.C_X := by
  intro h
  have hp := LinearCode.mem_dual.mp (show rep a - rep b ∈ Hamming743.code.dual from h)
    1 Steane713.ones_mem_hamming
  rw [dotProduct_sub, parity_rep, parity_rep, sub_eq_zero] at hp
  exact hab hp

/-- The physical encoding preserves the norm of every logical input. -/
theorem encode_isometry : encodeᴴ * encode = 1 := by
  ext a b
  let c : ℂ := (Real.sqrt 8 : ℂ)⁻¹
  change (star (c • css.cosetState (rep a)) ⬝ᵥ (c • css.cosetState (rep b))) = _
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  by_cases h : a = b
  · subst b
    rw [CSSCode.star_cosetState_dotProduct_self, card_X, one_apply_eq]
    have hs : (Real.sqrt 8 : ℂ) * (Real.sqrt 8 : ℂ) = 8 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [c, star_inv₀, Complex.star_def, Complex.conj_ofReal, Nat.cast_ofNat]
    rw [← mul_assoc, ← mul_inv, hs]
    norm_num
  · rw [CSSCode.star_cosetState_dotProduct_eq_zero (rep_sub_notMem h), one_apply_ne h]
    simp

/-- The two normalized logical kets span the existing Steane stabilizer code space. -/
theorem range_encode : LinearMap.range encode.mulVecLin = code.codeSpace := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have hb : rep b ∈ css.C_Z.dual := by
      simpa [css, LinearCode.dual_dual] using rep_mem b
    exact code.codeSpace.smul_mem ((Real.sqrt 8 : ℂ)⁻¹) (css.cosetState_mem_codeSpace hb)
  · rw [Matrix.finrank_range_mulVecLin_of_isometry encode_isometry, code.finrank_codeSpace,
      numLogical_code, ZMod.card]
    decide

/-- The chosen basis diagonalizes the code's transversal logical Z. -/
theorem logicalZ_encode (b : F2) :
    Pauli.toMatrix logicalZ *ᵥ encode.col b = ((-1 : ℂ) ^ b.val) • encode.col b := by
  have h1 : (1 : Word) ∈ css.C_X.dual := by
    simpa [css, LinearCode.dual_dual] using ones_mem_hamming
  change Pauli.toMatrix (Pauli.ofZ (1 : Word)) *ᵥ
    (((Real.sqrt 8 : ℂ)⁻¹) • css.cosetState (rep b)) = _
  rw [Matrix.mulVec_smul, CSSCode.toMatrix_ofZ_mulVec_cosetState h1, parity_rep, smul_comm]
  rfl

/-- The seven local measurement operators. Reading row `m` of the tensor product selects
one physical bra per wire. Each good slot spans the computational measurement. -/
noncomputable def circuit : LocCircuit ℂ (fun _ : Fin 7 => LocalOp) (Matrix Word Word ℂ) where
  good _ := ℂ ∙ (1 : LocalOp)
  eval :=
    { toFun := fun N => piKronecker N
      map_update_add' := fun N i A B => piKronecker_update_add N i A B
      map_update_smul' := fun N i c A => piKronecker_update_smul_eq_smul N i c A }

/-- The record-by-logical-input matrix of a preceding physical error followed by readout. -/
noncomputable def run (N : Fin 7 → LocalOp) (E : Matrix Word Word ℂ) : Matrix Word F2 ℂ :=
  circuit.eval N * E * encode

/-- With no input error and seven ideal measurements the raw amplitudes are the encoder rows. -/
@[simp] theorem run_ideal : run (fun _ => 1) 1 = encode := by
  change piKronecker (fun _ : Fin 7 => (1 : LocalOp)) * 1 * encode = encode
  rw [piKronecker_one, Matrix.mul_one, Matrix.one_mul]

private theorem agree_of_entry {Φ : Finset (Fin 7)} {N : Fin 7 → LocalOp}
    (hN : circuit.Supported Φ N) {m y : Word} (hne : circuit.eval N m y ≠ 0)
    {i : Fin 7} (hi : i ∉ Φ) : m i = y i := by
  have hprod : (∏ j, N j (m j) (y j)) ≠ 0 := hne
  have h := Finset.prod_ne_zero_iff.mp hprod i (mem_univ i)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hN i hi)
  by_contra hne'
  rw [← hc] at h
  simp [hne'] at h

private theorem distance_of_entry {R Φ : Finset (Fin 7)} {N : Fin 7 → LocalOp}
    {E : Matrix Word Word ℂ} (hN : circuit.Supported Φ N) (hE : ManyBody.IsSupportedOn E R)
    (hbudget : R.card + Φ.card ≤ 1) {m x : Word} (hne : (circuit.eval N * E) m x ≠ 0) :
    hammingNorm (m - x) ≤ 1 := by
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ y, circuit.eval N m y * E y x) ≠ 0 from hne)
  refine (hammingNorm_le_card_of_forall_notMem (S := R ∪ Φ) ?_).trans
    ((card_union_le ..).trans hbudget)
  intro i hi
  obtain ⟨hiR, hiΦ⟩ := not_or.mp (fun h => hi (mem_union.mpr h))
  have hmy := agree_of_entry hN (left_ne_zero_of_mul hy) hiΦ
  have hyx : y i = x i := by
    by_contra h
    exact right_ne_zero_of_mul hy (hE.apply_eq_zero hiR h)
  simp [hmy, hyx]

private theorem decode_of_run_ne_zero {R Φ : Finset (Fin 7)} {N : Fin 7 → LocalOp}
    {E : Matrix Word Word ℂ} (hN : circuit.Supported Φ N) (hE : ManyBody.IsSupportedOn E R)
    (hbudget : R.card + Φ.card ≤ 1) {m : Word} {b : F2} (hne : run N E m b ≠ 0) :
    decode m = b := by
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ x, (circuit.eval N * E) m x * encode x b) ≠ 0 from hne)
  apply decode_of_coset (x := x) _ (distance_of_entry hN hE hbudget (left_ne_zero_of_mul hx))
  by_contra h
  have henc := right_ne_zero_of_mul hx
  simp [encode, CSSCode.cosetState, h] at henc

/-- The conditional logical map for the full raw record is a scalar times the ideal
logical measurement bra. The scalar is exactly the surviving matrix entry, including phase. -/
theorem branch_correct {R Φ : Finset (Fin 7)} {N : Fin 7 → LocalOp} {E : Matrix Word Word ℂ}
    (hN : circuit.Supported Φ N) (hE : ManyBody.IsSupportedOn E R) (hbudget : R.card + Φ.card ≤ 1)
    (m : Word) : (run N E).row m = run N E m (decode m) • Pi.single (decode m) 1 := by
  funext b
  by_cases h : b = decode m
  · subst b
    simp [Matrix.row]
  · have hz : run N E m b = 0 := by
      by_contra hne
      exact h (decode_of_run_ne_zero hN hE hbudget hne).symm
    simp [Matrix.row, h, hz]

/-- An arbitrary faulty readout at site `i`, with ideal readout on the six other wires. -/
def singleFault (i : Fin 7) (A : LocalOp) : Fin 7 → LocalOp :=
  Function.update (fun _ => 1) i A

theorem supported_singleFault (i : Fin 7) (A : LocalOp) :
    circuit.Supported {i} (singleFault i A) := by
  intro j hj
  rw [singleFault, Function.update_of_ne (by simpa using hj : j ≠ i)]
  exact Submodule.mem_span_singleton_self 1

/-- The physical branch with a persistent environment at the faulty wire. Fixing its output
and input indices selects a two-by-two block of the joint operator. The other six measurements
are ideal. The output retains the environment after the seven physical qubits are consumed. -/
noncomputable def jointBranch {I O : Type*} (i : Fin 7) (F : Matrix (F2 × O) (F2 × I) ℂ)
    (m : Word) : Matrix (Unit × O) (F2 × I) ℂ :=
  of fun o a => run (singleFault i (F.submatrix (fun v => (v, o.2)) (fun v => (v, a.2))))
    1 m a.1

/-- Even with an arbitrary joint operator on the measured qubit and the environment, the
physical readout branch factors as the corrected logical measurement bra times a rest map. -/
theorem jointBranch_starCorrect {I O : Type*} [Fintype I] [DecidableEq I] (i : Fin 7)
    (F : Matrix (F2 × O) (F2 × I) ℂ) (m : Word) :
    jointBranch i F m ∈ starCorrect (1 : Matrix I I ℂ)
      (of fun (_ : Unit) (a : F2) => if a = decode m then (1 : ℂ) else 0) := by
  refine ⟨of fun o t => jointBranch i F m ((), o) (decode m, t), ?_⟩
  rw [one_kronecker_one, Matrix.mul_one]
  ext ⟨u, o⟩ ⟨a, t⟩
  cases u
  rw [kroneckerMap_apply]
  by_cases h : a = decode m
  · subst a
    simp
  · simp only [Matrix.of_apply, ite_eq_right h, zero_mul]
    change run (singleFault i _) 1 m a = 0
    by_contra hn
    exact h (decode_of_run_ne_zero (supported_singleFault i _)
      (ManyBody.isSupportedOn_one (X := fun _ : Fin 7 => F2) ∅) (by simp) hn).symm

/-- For one faulty physical measurement the amplitude is its actual matrix entry times the
coset amplitude. This covers diagonal faults, bit flips, both phases of Y, and arbitrary bras. -/
theorem singleFault_amplitude (i : Fin 7) (A : LocalOp) {x m : Word} {b : F2}
    (hx : x - rep b ∈ css.C_X) (hm : ∀ j ≠ i, m j = x j) :
    run (singleFault i A) 1 m b = A (m i) (x i) * (Real.sqrt 8 : ℂ)⁻¹ := by
  have hmx : correct m = x := by
    apply correct_eq (word_mem_of_coset hx)
    exact (hammingNorm_le_card_of_forall_notMem (S := {i}) (fun j hj => by
      simp [hm j (by simpa using hj)])).trans (by simp)
  rw [run, Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single x]
  · have hprod : (∏ j ∈ ({i} : Finset (Fin 7))ᶜ, (1 : LocalOp) (m j) (x j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      exact Matrix.one_apply.trans (ite_eq_left (hm j (by simpa using hj)))
    change piKronecker (Function.update (fun _ : Fin 7 => (1 : LocalOp)) i A) m x * encode x b = _
    rw [piKronecker_update_apply, hprod]
    simp [encode, CSSCode.cosetState, hx]
  · intro y _ hyx
    by_contra h
    have hy : y - rep b ∈ css.C_X := by
      by_contra hnot
      have he := right_ne_zero_of_mul h
      simp [encode, CSSCode.cosetState, hnot] at he
    have hdist := distance_of_entry (supported_singleFault i A)
      (ManyBody.isSupportedOn_one (X := fun _ : Fin 7 => F2) ∅) (by simp)
      (show (circuit.eval (singleFault i A) * (1 : Matrix Word Word ℂ)) m y ≠ 0 by
        simpa using left_ne_zero_of_mul h)
    exact hyx ((correct_eq (word_mem_of_coset hy) hdist).symm.trans hmx)
  · simp

/-- A physical Y at any of the seven measurement locations flips the raw bit at that site.
On either logical representative the decoder returns the original bit and the branch keeps
the signed imaginary amplitude of Y. -/
theorem yFault_flipped_record (i : Fin 7) (b : F2) :
    let m := rep b + Pi.single i 1
    decode m = b ∧ run (singleFault i pauliY) 1 m b =
      (Complex.I * (-1 : ℂ) ^ b.val) * (Real.sqrt 8 : ℂ)⁻¹ := by
  dsimp only
  have hx : rep b - rep b ∈ css.C_X := by simp
  constructor
  · apply decode_of_coset hx
    rw [add_sub_cancel_left, hammingNorm_single i one_ne_zero]
  · rw [singleFault_amplitude i pauliY hx (fun j hj => by simp [Pi.single_eq_of_ne hj])]
    simp only [Pi.add_apply, Pi.single_eq_same, rep]
    congr 1
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      norm_num [pauliY, pauliZ, pauliX, Matrix.mul_diagonal, show (1 : F2).val = 1 from rfl]

/-- Computational-basis projectors for a decoded bit and for its set of raw records. -/
def outcome {ι : Type*} [DecidableEq ι] (f : ι → F2) (b : F2) : Matrix ι ι ℂ :=
  diagonal fun x => if f x = b then 1 else 0

/-- Coarse-graining all records which decode to a bit intertwines with its logical projector. -/
theorem outcome_run {R Φ : Finset (Fin 7)} {N : Fin 7 → LocalOp} {E : Matrix Word Word ℂ}
    (hN : circuit.Supported Φ N) (hE : ManyBody.IsSupportedOn E R) (hbudget : R.card + Φ.card ≤ 1)
    (b : F2) : outcome decode b * run N E = run N E * outcome id b := by
  ext m a
  rw [outcome, outcome, diagonal_mul, mul_diagonal]
  by_cases h : run N E m a = 0
  · simp [h]
  · rw [decode_of_run_ne_zero hN hE hbudget h]
    simp [mul_comm]

/-- A complete instrument gives exactly the ideal two-outcome logical POVM. Completeness
refers to the physical Kraus operators before encoding and is the trace-preservation condition. -/
theorem corrected_effect {κ : Type*} [Fintype κ] (N : κ → Fin 7 → LocalOp)
    (E : κ → Matrix Word Word ℂ) (R Φ : κ → Finset (Fin 7))
    (hN : ∀ k, circuit.Supported (Φ k) (N k)) (hE : ∀ k, ManyBody.IsSupportedOn (E k) (R k))
    (hbudget : ∀ k, (R k).card + (Φ k).card ≤ 1)
    (hcomplete : ∑ k, (circuit.eval (N k) * E k)ᴴ * (circuit.eval (N k) * E k) = 1)
    (b : F2) : ∑ k, (run (N k) (E k))ᴴ * (outcome decode b * run (N k) (E k)) =
      outcome id b := by
  simp_rw [fun k => outcome_run (hN k) (hE k) (hbudget k) b]
  simp_rw [← Matrix.mul_assoc]
  rw [← Matrix.sum_mul]
  let A := fun k => circuit.eval (N k) * E k
  have h : ∑ k, (run (N k) (E k))ᴴ * run (N k) (E k) = 1 := by
    calc
      _ = ∑ k, encodeᴴ * ((A k)ᴴ * A k) * encode := by
        apply Finset.sum_congr rfl
        intro k _
        change (A k * encode)ᴴ * (A k * encode) = _
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = encodeᴴ * (∑ k, (A k)ᴴ * A k) * encode := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by rw [hcomplete, Matrix.mul_one, encode_isometry]
  rw [h, Matrix.one_mul]

/-- Any trace-preserving single-qubit channel at one of the seven readouts gives the ideal
logical measurement effects. Its one-wire normalization implies the full physical normalization. -/
theorem singleFault_effect (i : Fin 7) (K : KrausFamily F2 F2) (hK : K.IsTP) (b : F2) :
    ∑ k, (run (singleFault i (K.op k)) 1)ᴴ *
      (outcome decode b * run (singleFault i (K.op k)) 1) = outcome id b := by
  apply corrected_effect _ _ (fun _ => ∅) (fun _ => {i})
    (fun k => supported_singleFault i (K.op k)) (fun _ => ManyBody.isSupportedOn_one ∅)
    (fun _ => by simp)
  simp only [Matrix.mul_one]
  change ∑ k, (piKronecker (Function.update (fun _ => (1 : LocalOp)) i (K.op k)))ᴴ *
    piKronecker (Function.update (fun _ => (1 : LocalOp)) i (K.op k)) = 1
  simp_rw [← Qubit.onSite_eq_piKronecker, Qubit.onSite_conjTranspose, Qubit.onSite_mul,
    Qubit.onSite_eq_piKronecker]
  let lift := circuit.eval.toLinearMap (fun _ => 1) i
  change ∑ k, lift ((K.op k)ᴴ * K.op k) = 1
  rw [← map_sum, hK]
  exact (Qubit.onSite_eq_piKronecker i 1).symm.trans (Qubit.onSite_one i)

end Steane713.Readout
