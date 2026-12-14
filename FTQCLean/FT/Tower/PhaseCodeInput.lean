/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.InputSteane
import FTQCLean.FT.Tower.MagicTower
import FTQCLean.FT.Tower.PhaseCodeBorn

/-!
# The phase code on arbitrary encoded inputs, under the Steane tower

`FTQCLean.FT.Tower.PhaseCodeBorn` proves the threshold of the three-qubit phase code feeding the
quantum Steane tower for CSS circuits started in `|0…0⟩`, through the two-bit sampling semantics
(which needs every location to act on prepared qubits and cannot represent magic states). This
file proves Lemma 14.5 for the phase code directly in the Born rule, on **arbitrary input density
matrices** encoded in the phase code, and composes it with the Steane tower on encoded inputs of
`FTQCLean.FT.Tower.InputSteane` (`MTower.towerI`). Magic states (`|A⟩ = T|+⟩`, `|Y⟩ = S|+⟩`) can
thus be fed to CSS circuits protected by the phase code and the Steane tower under biased noise.

## The proof

* **The encoder** (`PhaseInput.encode`): every data block of `PFT(D)` carries the uniform
  superposition of the words of parity `z` (the `X`-basis repetition code), the ancillas `|0⟩`.
  A signed Pauli operator `(s, u, v)` of `D` lifts (`PhaseInput.LiftP`) to the operators of
  `PFT(D)` with the same sign, an `X` word of parity `u q` and the `Z` word `(v q, v q, v q)` on
  every data block, identity on the ancillas; their expectations on the encoded input agree
  (`PhaseInput.trace_encode_hmat`).
* **The ideal part in the Heisenberg picture** (`PhaseInput.lift_suffix`): the backward evolution
  through the blocks of `PFT(D)` of a lift is a lift of the backward evolution through `D`, with
  the decoded character (`PhaseInput.aOf`) and for every admissible character (`PhaseInput.Adm`:
  even weight on the records of every EC gadget). The gadgets are checked once on their local
  qubits by kernel computation (`PhaseInput.ec_local` … `PhaseInput.cnot_local`) and placed by
  `PhaseInput.hback_place'`. Hence `PhaseInput.heisI_pft`, `PhaseInput.fhatI_pft`.
* **Valid records and the decoder**: the ideal records on the encoded input record constant
  words at every EC gadget and every transversal measurement (`PhaseInput.valid_of_supportI`, from
  checks of decoded character `0`); on them the decoder of `PhaseTower.pft` is the linear decoder
  `PhaseInput.tm` (`PhaseInput.decR_valid`) and is additive (`PhaseInput.decR_add`). The decoded
  ideal records have the ideal record distribution of `D` (`PhaseInput.pushI_pft`).
* **The frame part** (`PhaseInput.frame_simP`): the Pauli frame of `PFT(D)` decodes, by
  `PhaseTower.sim_z` and `PhaseTower.sim_x` at the tape `0`, to a frame of `D` whose faults at the
  good locations act trivially (`HTower.gaugeF`), and are removed (`MTower.exists_confinedI`).

## Main statements

* `PhaseInput.bornLawI_pft` (**Lemma 14.5 for the phase code, Born rule, any input**): if every
  good extended rectangle of `PFT(D)` carries at most one phase fault and no other fault, the
  Born-rule outcome distribution of `PFT(D)` on the encoded input is that of `D` on the input with
  Pauli faults at the bad locations only.
* `PhaseInput.phaseReductionI`: biased noise on `PFT(D)` on the encoded input and Pauli noise on
  `D` on the input form a `LevelReduction` (two phase faults or one other fault in an extended
  rectangle of at most `51` locations), with rate at most `C(51, 2) p_Z² + 51 p_X`
  (`PhaseInput.rate_phaseReductionI_le`).
* `PhaseInput.phaseInput_statDist_le` (**Theorem 14.7 for the phase code under the Steane tower,
  any input**): for a CSS circuit `C` with `T` locations on an input `ρ` and
  `p_b = C(51, 2) p_Z² + 51 p_X ≤ p_th = 1 / 327645`, the Born-rule outcome distribution of the
  phase-code simulation of the level `l` of the Steane tower, on `ρ` encoded `l` times in the
  Steane code and once in the phase code, under adversarial local stochastic biased noise, is
  within `T p_th (p_b / p_th) ^ (2 ^ l)` of that of `C` on `ρ`;
  `PhaseInput.phaseInput_toleratesRate` (Theorem 10.4 in the same setting).
* `PhaseInput.tCSS_phaseCode_statDist_le`: the `T` injection without its feed-forward, a CSS
  circuit, on `|0⟩ ⊗ |A⟩` (`PhaseInput.bornLawI_tCSS`: outcome `0` with probability
  `(2 + √2) / 4`), under phase rate `10⁻⁵`, above the Steane threshold.

## Restrictions

* The encoded input is noiseless (as in `MTower.towerI_statDist_le`): the preparation of encoded
  magic states (distillation, Section 13.4) is not modelled here.
* `D` and all levels are CSS circuits (`PhaseInput.IsCSS`): no logical `H̄`, `S̄` or `T̄` location
  of the phase code. The book's gadgets for them (`Q` of Figure 15.10, `R_{π/4}` by `|Y⟩`,
  `R_{π/8}` by `|A⟩`) are identities checked in `FTQCLean.FT.Tower.PhaseCodeGates`; using the
  magic-state inputs of this file they become CSS circuits with corrections, but the corrections
  of `R_{π/8}` (and of `Q`) are Clifford gates conditioned on outcomes (feed-forward), which a
  fixed CSS program cannot express, and the compilation identity of `R_{π/4}` with its Pauli
  correction folded into the readout is not proved here.
* The noise model is that of `PhaseTower.phaseReduction`: Pauli faults fixed in advance, phase
  faults at rate `p_Z` and other faults at rate `p_X` at every location, `CNOT`s included (no
  physical bias-preserving `CNOT` is modelled).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Lemma 14.5, Theorems 14.6, 14.7 and 10.4, magic-state injection
(Section 13.2), Section 2.3 (the Born rule).
-/

open Matrix Finset

open scoped ComplexOrder

namespace PhaseInput

open CSSTower HTower PhaseTower

/-! ### Bits of a block -/

/-- The parity of a word of `F2`, as a bit. -/
theorem sum_w3 (w : Fin 3 → F2) : ∑ i, w i = bf (par3 fun i => MTower.tb (w i)) := by
  revert w; decide

theorem card_par3 (b : F2) : Fintype.card {w : W3 // bf (par3 w) = b} = 4 := by
  revert b; decide

/-! ### The encoder of the phase code -/

section Encode

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)}

/-- The word of the data block `q` of a basis state of `PFT(D)`. -/
def pblk (y : PQ P → F2) (q : Q) : W3 := fun i => MTower.tb (y (Sum.inl (q, i)))

/-- **A valid basis state**: the ancillas are `0` (each data block may hold any word). -/
def Valid (y : PQ P → F2) : Prop := ∀ b, y (Sum.inr b) = 0

instance (y : PQ P → F2) : Decidable (Valid y) := inferInstanceAs (Decidable (∀ _, _))

/-- **The logical value of a basis state**: the parities of its data blocks. -/
def lval (y : PQ P → F2) : Q → F2 := fun q => bf (par3 (pblk y q))

/-- The normalization `4 ^ (-|Q| / 2) = 2 ^ (-|Q|)` of the encoder. -/
noncomputable def nrm (Q : Type) [Fintype Q] : ℝ := (2 : ℝ)⁻¹ ^ Fintype.card Q

variable (P) in
/-- **The encoder of the phase code**, block by block: `|z⟩` goes to the uniform superposition of
the basis states with ancillas `0` whose data blocks have the parities `z` (for one block, `|0̄⟩`
is the uniform superposition of the even words, `|1̄⟩` of the odd ones: the `X`-basis repetition
code `|±̄⟩ = |±±±⟩`). -/
noncomputable def encM : Matrix (PQ P → F2) (Q → F2) ℂ := fun y z =>
  if Valid y ∧ lval y = z then (nrm Q : ℂ) else 0

variable (P) in
/-- **The encoded input** `E ρ Eᴴ`. -/
noncomputable def encode (ρ : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (PQ P → F2) (PQ P → F2) ℂ :=
  encM P * ρ * (encM P)ᴴ

theorem encM_mul (M : Matrix (Q → F2) (Q → F2) ℂ) (y : PQ P → F2) (z : Q → F2) :
    (encM P * M) y z = if Valid y then (nrm Q : ℂ) * M (lval y) z else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : Valid y
  · rw [Finset.sum_eq_single (lval y) (fun b _ hb => by simp [encM, Ne.symm hb]) (by simp)]
    simp [encM, hy]
  · simp [encM, hy]

theorem mul_encMH (N : Matrix (PQ P → F2) (Q → F2) ℂ) (y y' : PQ P → F2) :
    (N * (encM P)ᴴ) y y' = if Valid y' then N y (lval y') * (nrm Q : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : Valid y'
  · rw [Finset.sum_eq_single (lval y') (fun b _ hb => by simp [encM, Ne.symm hb]) (by simp)]
    simp [encM, hy]
  · simp [encM, hy]

theorem encode_apply (ρ : Matrix (Q → F2) (Q → F2) ℂ) (y y' : PQ P → F2) :
    encode P ρ y y' = if Valid y ∧ Valid y' then
      ((nrm Q ^ 2 : ℝ) : ℂ) * ρ (lval y) (lval y') else 0 := by
  rw [encode, mul_encMH, encM_mul]
  by_cases hy : Valid y <;> by_cases hy' : Valid y' <;> simp [hy, hy']
  ring

/-- The valid basis states of a given logical value, block by block. -/
def fibEquiv (z : Q → F2) :
    {y : PQ P → F2 // Valid y ∧ lval y = z} ≃ ∀ q, {w : W3 // bf (par3 w) = z q} where
  toFun y q := ⟨pblk y.val q, congrFun y.property.2 q⟩
  invFun f := ⟨fun p => Sum.elim (fun x => bf ((f x.1).val x.2)) (fun _ => 0) p,
    ⟨fun _ => rfl, funext fun q => by
      have e : pblk (P := P) (fun p => Sum.elim (fun x => bf ((f x.1).val x.2)) (fun _ => 0) p) q =
          (f q).val := funext fun i => MTower.tb_bf _
      rw [lval, e]; exact (f q).property⟩⟩
  left_inv y := Subtype.ext (funext fun p => by
    rcases p with ⟨q, i⟩ | b
    · exact MTower.bf_tb _
    · exact (y.property.1 b).symm)
  right_inv f := funext fun q => Subtype.ext (funext fun i => by
    change MTower.tb (bf ((f q).val i)) = (f q).val i
    exact MTower.tb_bf _)

/-- **`4 ^ |Q|` valid basis states of each logical value.** -/
theorem card_fiber (z : Q → F2) :
    (Finset.univ.filter fun y : PQ P → F2 => Valid y ∧ lval y = z).card = 4 ^ Fintype.card Q := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fibEquiv z), Fintype.card_pi]
  simp [card_par3]

/-- **Summing over the valid basis states** sums over the logical values, `4 ^ |Q|` times. -/
theorem sum_valid (g : (Q → F2) → ℂ) :
    ∑ y : PQ P → F2, (if Valid y then g (lval y) else 0) = 4 ^ Fintype.card Q * ∑ z, g z := by
  have e : ∀ y : PQ P → F2, (if Valid y then g (lval y) else 0) =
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
theorem nrm_sq_mul : ((nrm Q ^ 2 : ℝ) : ℂ) * 4 ^ Fintype.card Q = 1 := by
  have h : nrm Q ^ 2 * 4 ^ Fintype.card Q = 1 := by
    rw [nrm, ← pow_mul, mul_comm (Fintype.card Q), pow_mul, ← mul_pow]
    norm_num
  exact_mod_cast h

end Encode

/-! ### Lifted operators -/

section Lift

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The `X` word of the data block `q` of an operator of `PFT(D)`. -/
def bU (x : HV (PQ P)) (q : Q) : W3 := fun i => x.2.1 (Sum.inl (q, i))

/-- The `Z` word of the data block `q` of an operator of `PFT(D)`. -/
def bV (x : HV (PQ P)) (q : Q) : W3 := fun i => x.2.2 (Sum.inl (q, i))

/-- **A lift of a signed Pauli operator of `D`** to `PFT(D)`: the same sign; on every data block an
`X` word of parity the `X` bit of the operator of `D` and the constant `Z` word of its `Z` bit;
nothing on the ancillas. -/
def LiftP (w : HV Q) (x : HV (PQ P)) : Prop :=
  x.1 = w.1 ∧ (∀ q, par3 (bU x q) = w.2.1 q ∧ bV x q = cst3 (w.2.2 q)) ∧
    ∀ b, x.2.1 (Sum.inr b) = false ∧ x.2.2 (Sum.inr b) = false

/-- A lift of a signed Pauli operator or of zero. -/
def LiftO : HW Q → HW (PQ P) → Prop
  | none, none => True
  | some w, some x => LiftP w x
  | _, _ => False

variable {u v : Q → Bool} {U V : PQ P → Bool}

theorem valid_add (hL : ∀ b, U (Sum.inr b) = false) (y : PQ P → F2) :
    Valid (y + toF U) ↔ Valid y := by
  have ha : ∀ b, (y + toF U) (Sum.inr b) = y (Sum.inr b) := fun b => by simp [hL b]
  simp only [Valid, ha]

theorem lval_add {s s' : Bool} (hL : LiftP (P := P) (s, u, v) (s', U, V)) (y : PQ P → F2) :
    lval (y + toF U) = lval y + toF u := by
  funext q
  have e : pblk (y + toF U) q = pblk y q + bU (s', U, V) q := by
    funext i
    simp only [pblk, Pi.add_apply, toF_apply, MTower.tb_add, MTower.tb_bf, bU]
  simp only [lval, e, par3_add, (hL.2.1 q).1, bf_add, Pi.add_apply, toF_apply]

variable [Fintype Q] [Fintype L]

theorem dot_lval {s s' : Bool} (hL : LiftP (P := P) (s, u, v) (s', U, V)) (y : PQ P → F2) :
    toF V ⬝ᵥ y = toF v ⬝ᵥ lval y := by
  have hb : ∀ q, ∑ i : Fin 3, toF V (Sum.inl (q, i)) * y (Sum.inl (q, i)) =
      toF v q * lval y q := by
    intro q
    have hV : ∀ i, V (Sum.inl (q, i)) = v q := fun i => congrFun (hL.2.1 q).2 i
    simp only [toF_apply, hV, ← Finset.mul_sum, lval]
    rw [sum_w3]
    rfl
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : ∑ b, toF V (Sum.inr b) * y (Sum.inr b) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      have h : V (Sum.inr b) = false := (hL.2.2 b).2
      rw [toF_apply, h]; simp
  rw [h0, add_zero, dotProduct]
  exact Finset.sum_congr rfl fun q _ => hb q

/-- **The expectation of a lifted Pauli operator on an encoded input** is that of the logical
Pauli operator on the input. -/
theorem trace_encode_hmat (ρ : Matrix (Q → F2) (Q → F2) ℂ) {w : HV Q} {x : HV (PQ P)}
    (hL : LiftP w x) : trace (encode P ρ * hmat x) = trace (ρ * hmat w) := by
  obtain ⟨s, u, v⟩ := w
  obtain ⟨s', U, V⟩ := x
  have hs : s' = s := hL.1
  subst hs
  simp only [hmat, Matrix.mul_smul, Matrix.trace_smul]
  congr 1
  rw [MTower.trace_mul_pmat, MTower.trace_mul_pmat]
  have e : ∀ y : PQ P → F2, encode P ρ y (y + toF U) * sg (toF V ⬝ᵥ y) =
      if Valid y then ((nrm Q ^ 2 : ℝ) : ℂ) *
        (ρ (lval y) (lval y + toF u) * sg (toF v ⬝ᵥ lval y)) else 0 := by
    intro y
    rw [encode_apply]
    by_cases hy : Valid y
    · have hy' : Valid (y + toF U) := (valid_add (fun b => (hL.2.2 b).1) y).mpr hy
      simp only [hy, hy', and_self, ↓reduceIte, lval_add hL, dot_lval hL y, mul_assoc]
    · simp [hy]
  simp only [e]
  rw [sum_valid (fun z => ((nrm Q ^ 2 : ℝ) : ℂ) * (ρ z (z + toF u) * sg (toF v ⬝ᵥ z))),
    ← Finset.mul_sum, ← mul_assoc, mul_comm (4 ^ Fintype.card Q : ℂ), nrm_sq_mul, one_mul]

theorem trace_encode_hmatO (ρ : Matrix (Q → F2) (Q → F2) ℂ) {W : HW Q} {X : HW (PQ P)}
    (hL : LiftO W X) : trace (encode P ρ * hmatO X) = trace (ρ * hmatO W) := by
  rcases W with _ | w <;> rcases X with _ | x
  · simp [hmatO]
  · exact hL.elim
  · exact hL.elim
  · exact trace_encode_hmat ρ hL

theorem trace_encode (ρ : Matrix (Q → F2) (Q → F2) ℂ) : trace (encode P ρ) = trace ρ := by
  have h := trace_encode_hmat (P := P) ρ (w := (false, 0, 0)) (x := (false, 0, 0))
    ⟨rfl, fun q => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have p1 : pmat (0 : PQ P → F2) 0 = 1 := map_one _
  have p2 : pmat (0 : Q → F2) 0 = 1 := map_one _
  simpa [hmat, toF, p1, p2] using h

/-- **The encoded input of a density matrix is a density matrix.** -/
theorem isDensity_encode {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    MTower.IsDensity (encode P ρ) where
  psd := hρ.psd.mul_mul_conjTranspose_same (encM P)
  trace_eq := by rw [trace_encode, hρ.trace_eq]

end Lift

/-! ### Programs placed along an injective map, in the Heisenberg picture -/

section Place

variable {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] {ι : Q₁ → Q₂}

/-- **The local operator `w'` written into `x` along `ι`** (the sign is that of `w'`). -/
noncomputable def place (ι : Q₁ → Q₂) (x : HV Q₂) (w' : HV Q₁) : HV Q₂ :=
  (w'.1, Function.extend ι w'.2.1 x.2.1, Function.extend ι w'.2.2 x.2.2)

/-- The operator `x` seen through `ι`. -/
def restr (ι : Q₁ → Q₂) (x : HV Q₂) : HV Q₁ := (x.1, x.2.1 ∘ ι, x.2.2 ∘ ι)

theorem extend_update (hι : Function.Injective ι) (f : Q₁ → Bool) (g : Q₂ → Bool) (q : Q₁)
    (b : Bool) : Function.extend ι (Function.update f q b) g =
      Function.update (Function.extend ι f g) (ι q) b := by
  funext y
  by_cases hy : ∃ a, ι a = y
  · obtain ⟨a, rfl⟩ := hy
    rw [hι.extend_apply]
    by_cases ha : a = q
    · subst ha; simp
    · rw [Function.update_of_ne ha, Function.update_of_ne (hι.ne ha), hι.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy, Function.update_of_ne (fun h => hy ⟨q, h.symm⟩),
      Function.extend_apply' _ _ _ hy]

omit [DecidableEq Q₁] [DecidableEq Q₂] in
theorem place_restr (hι : Function.Injective ι) (x : HV Q₂) : place ι x (restr ι x) = x := by
  obtain ⟨s, u, v⟩ := x
  have e : ∀ f : Q₂ → Bool, Function.extend ι (f ∘ ι) f = f := fun f => by
    funext y
    by_cases hy : ∃ a, ι a = y
    · obtain ⟨a, rfl⟩ := hy
      exact hι.extend_apply _ _ a
    · exact Function.extend_apply' _ _ _ hy
  simp [place, restr, e]

theorem hbase_place (hι : Function.Injective ι) (b h c : Bool) (op : Op Q₁) (x : HV Q₂)
    (w' : HV Q₁) :
    hbase b h c (op.map ι hι) (place ι x w') = (hbase b h c op w').map (place ι x) := by
  obtain ⟨s, u, v⟩ := w'
  cases op with
  | prep q =>
    cases b <;> simp only [hbase, Op.map, place, hι.extend_apply, Bool.false_eq_true,
      ↓reduceIte] <;> split_ifs <;> simp [place, extend_update hι]
  | cnot a t hat =>
    cases b <;> simp [hbase, Op.map, place, hι.extend_apply, extend_update hι]
  | meas q =>
    cases b <;> simp only [hbase, Op.map, place, hι.extend_apply, Bool.false_eq_true,
      ↓reduceIte] <;> split_ifs <;> simp [place, extend_update hι]
  | wait q =>
    cases h <;> simp [hbase, Op.map, place, hι.extend_apply, extend_update hι]

variable [Fintype Q₁] [Fintype Q₂] {L₁ L : Type}

/-- **A program placed along `ι`** (and new labels): its backward evolution without faults
changes only the image of `ι`, as the local program on the operator seen through `ι`. -/
theorem hback_place (hι : Function.Injective ι) (lab : L₁ → L) (Pl : List (L₁ × Op Q₁))
    (β had a : L → Bool) (x : HV Q₂) (w' : HV Q₁) :
    hback β had a 0 (Pl.map fun y => (lab y.1, y.2.map ι hι)) (some (place ι x w')) =
      (hback (β ∘ lab) (had ∘ lab) (a ∘ lab) 0 Pl (some w')).map (place ι x) := by
  induction Pl with
  | nil => rfl
  | cons y Pl ih =>
    rw [List.map_cons, hback_zero_cons, hback_zero_cons, ih]
    cases hback (β ∘ lab) (had ∘ lab) (a ∘ lab) 0 Pl (some w') with
    | none => rfl
    | some w'' =>
      simp only [Option.map_some, Option.bind_some, Function.comp_apply]
      exact hbase_place hι _ _ _ _ x w''

theorem hback_place' (hι : Function.Injective ι) (lab : L₁ → L) (Pl : List (L₁ × Op Q₁))
    (β had a : L → Bool) (x : HV Q₂) :
    hback β had a 0 (Pl.map fun y => (lab y.1, y.2.map ι hι)) (some x) =
      (hback (β ∘ lab) (had ∘ lab) (a ∘ lab) 0 Pl (some (restr ι x))).map (place ι x) := by
  conv_lhs => rw [← place_restr hι x]
  exact hback_place hι lab Pl β had a x _

end Place

/-! ### The gadgets on their local qubits -/

section Local

/-- The character of the EC gadget with the word `w` on its measurements. -/
def ecCh (w : W3) : Fin 11 → Bool :=
  ![false, false, false, false, false, false, false, false, w 0, w 1, w 2]

/-- The character of a gadget with the word `w` on its transversal labels and `c` on `6`. -/
def gCh (w : W3) (c : Bool) : Fin 7 → Bool := ![false, false, w 0, w 1, w 2, false, c]

set_option maxRecDepth 20000 in
/-- **The EC gadget in the Heisenberg picture**: a lifted operator on the data block and nothing on
the ancilla block is kept when the character of the measurements has even parity, and then its
`X` word moves by the character. -/
theorem ec_local : ∀ (s : Bool) (U : W3) (v : Bool) (w : W3),
    hback ecBasisL (fun _ => false) (ecCh w) 0 (progL ecOpL)
      (some (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) =
      if par3 w then none else some (s, Sum.elim (U + w) 0, Sum.elim (cst3 v) 0) := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- **The preparation gadgets in the Heisenberg picture**: `|+̄⟩` keeps an operator with `Z` bit
`0`, `|0̄⟩` one with `X` bit `0` (the parity of the `X` word), and both erase the block. -/
theorem prep_local : ∀ (b s : Bool) (U : W3) (v : Bool),
    hback (gBasis b) (fun _ => false) (fun _ => false) 0 (progL (prepOpL b))
      (some (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) =
      if (if b then v else par3 U) then none else some (s, 0, 0) := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- **The measurement gadgets in the Heisenberg picture**: the transversal `X` measurement keeps an
operator with `Z` bit `0` and moves its `X` word by the character; the `Z` measurement through the
parity ancilla keeps an operator with `X` bit `0` and adds the character to its `Z` bit. -/
theorem meas_local : ∀ (b s : Bool) (U : W3) (v : Bool) (w : W3) (c : Bool),
    hback (gBasis b) (fun _ => false) (gCh w c) 0 (progL (measOpL b))
      (some (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) =
      if b then (if v then none else some (s, Sum.elim (U + w) 0, Sum.elim (cst3 v) 0))
      else (if par3 U then none else some (s, Sum.elim U 0, Sum.elim (cst3 (v + c)) 0)) := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- **The wait gadget in the Heisenberg picture.** -/
theorem wait_local : ∀ (b s : Bool) (U : W3) (v : Bool),
    hback (gBasis b) (fun _ => false) (fun _ => false) 0 (progL waitOpL)
      (some (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) =
      some (s, Sum.elim U 0, Sum.elim (cst3 v) 0) := by
  decide +kernel

/-- Decidable equality of the operators on the qubits of the `CNOT` gadget. -/
instance instDecEqHWGQ2 : DecidableEq (HW GQ2) := by
  have h : DecidableEq (GQ2 → Bool) := inferInstance
  have h2 : DecidableEq (Bool × (GQ2 → Bool) × (GQ2 → Bool)) := inferInstance
  exact inferInstanceAs (DecidableEq (Option (Bool × (GQ2 → Bool) × (GQ2 → Bool))))

set_option maxRecDepth 20000 in
/-- **The `CNOT` gadget in the Heisenberg picture**: the transversal `CNOT` acts word by word. -/
theorem cnot_local : ∀ (b s : Bool) (Ua Uc : W3) (va vc : Bool),
    hback (gBasis b) (fun _ => false) (fun _ => false) 0 (progL cnotOpL)
      (some (s, Sum.elim (Sum.elim Ua Uc) 0, Sum.elim (Sum.elim (cst3 va) (cst3 vc)) 0)) =
      if b then some (s, Sum.elim (Sum.elim (Ua + Uc) Uc) 0,
        Sum.elim (Sum.elim (cst3 va) (cst3 (vc + va))) 0)
      else some (s, Sum.elim (Sum.elim Ua (Uc + Ua)) 0,
        Sum.elim (Sum.elim (cst3 (va + vc)) (cst3 vc)) 0) := by
  decide +kernel

end Local

/-! ### The gadgets placed in `PFT(D)` -/

section Global

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem ext_at {G : Type} {ι : G → PQ P} (hι : Function.Injective ι) (f : G → Bool)
    (g : PQ P → Bool) {a : G} {y : PQ P} (h : ι a = y) : Function.extend ι f g y = f a := by
  subst h
  exact hι.extend_apply f g a

theorem ext_off {G : Type} {ι : G → PQ P} (f : G → Bool) (g : PQ P → Bool) {y : PQ P}
    (h : ∀ a, ι a ≠ y) : Function.extend ι f g y = g y :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h a ha

/-- The operator `x` seen through the placement of a one-block gadget. -/
theorem restr_ι1 {w : HV Q} {x : HV (PQ P)} (hL : LiftP w x) (q : Q) (l : L) :
    restr (ι1 P q l) x = (w.1, Sum.elim (bU x q) 0, Sum.elim (cst3 (w.2.2 q)) 0) := by
  refine Prod.ext hL.1 (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · rcases g with i | i
    · rfl
    · exact (hL.2.2 _).1
  · rcases g with i | i
    · exact congrFun (hL.2.1 q).2 i
    · exact (hL.2.2 _).2

/-- The operator `x` seen through the placement of an EC gadget. -/
theorem restr_ιE {w : HV Q} {x : HV (PQ P)} (hL : LiftP w x) (q : Q) (k : Lnk P) :
    restr (ιE P q k) x = (w.1, Sum.elim (bU x q) 0, Sum.elim (cst3 (w.2.2 q)) 0) := by
  refine Prod.ext hL.1 (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · rcases g with i | i
    · rfl
    · exact (hL.2.2 _).1
  · rcases g with i | i
    · exact congrFun (hL.2.1 q).2 i
    · exact (hL.2.2 _).2

/-- The operator `x` seen through the placement of the `CNOT` gadget. -/
theorem restr_ι2 {w : HV Q} {x : HV (PQ P)} (hL : LiftP w x) (a c : Q) (l : L) :
    restr (ι2 P a c l) x = (w.1, Sum.elim (Sum.elim (bU x a) (bU x c)) 0,
      Sum.elim (Sum.elim (cst3 (w.2.2 a)) (cst3 (w.2.2 c))) 0) := by
  refine Prod.ext hL.1 (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · rcases g with (i | i) | i
    · rfl
    · rfl
    · exact (hL.2.2 _).1
  · rcases g with (i | i) | i
    · exact congrFun (hL.2.1 a).2 i
    · exact congrFun (hL.2.1 c).2 i
    · exact (hL.2.2 _).2

/-- **Writing a lifted block back by a one-block gadget.** -/
theorem liftP_place1 {w : HV Q} {x : HV (PQ P)} (hL : LiftP w x) (q : Q) (l : L) (s : Bool)
    (U : W3) (v : Bool) :
    LiftP (s, Function.update w.2.1 q (par3 U), Function.update w.2.2 q v)
      (place (ι1 P q l) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) := by
  have hι := ι1_injective P q l
  refine ⟨rfl, fun q' => ?_, fun b => ?_⟩
  · by_cases hq : q' = q
    · subst hq
      have e1 : bU (place (ι1 P q' l) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = U :=
        funext fun i => ext_at hι _ _ (a := Sum.inl i) rfl
      have e2 : bV (place (ι1 P q' l) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = cst3 v :=
        funext fun i => ext_at hι _ _ (a := Sum.inl i) rfl
      simp [e1, e2]
    · have hoff : ∀ i a, ι1 P q l a ≠ Sum.inl (q', i) := fun i a h => by
        rcases a with j | j <;> simp_all [ι1]
      have e1 : bU (place (ι1 P q l) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = bU x q' :=
        funext fun i => ext_off _ _ (hoff i)
      have e2 : bV (place (ι1 P q l) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = bV x q' :=
        funext fun i => ext_off _ _ (hoff i)
      simp only [e1, e2, Function.update_of_ne hq]
      exact hL.2.1 q'
  · by_cases hb : ∃ a, ι1 P q l a = Sum.inr b
    · obtain ⟨a, ha⟩ := hb
      rcases a with j | j
      · simp [ι1] at ha
      · exact ⟨ext_at hι _ _ ha, ext_at hι _ _ ha⟩
    · have hb' : ∀ a, _ ≠ Sum.inr b := fun a ha => hb ⟨a, ha⟩
      exact ⟨(ext_off _ _ hb').trans (hL.2.2 b).1, (ext_off _ _ hb').trans (hL.2.2 b).2⟩

/-- **Writing a lifted block back by an EC gadget.** -/
theorem liftP_placeE {w : HV Q} {x : HV (PQ P)} (hL : LiftP w x) (q : Q) (k : Lnk P) (s : Bool)
    (U : W3) (v : Bool) :
    LiftP (s, Function.update w.2.1 q (par3 U), Function.update w.2.2 q v)
      (place (ιE P q k) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) := by
  have hι := ιE_injective P q k
  refine ⟨rfl, fun q' => ?_, fun b => ?_⟩
  · by_cases hq : q' = q
    · subst hq
      have e1 : bU (place (ιE P q' k) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = U :=
        funext fun i => ext_at hι _ _ (a := Sum.inl i) rfl
      have e2 : bV (place (ιE P q' k) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = cst3 v :=
        funext fun i => ext_at hι _ _ (a := Sum.inl i) rfl
      simp [e1, e2]
    · have hoff : ∀ i a, ιE P q k a ≠ Sum.inl (q', i) := fun i a h => by
        rcases a with j | j <;> simp_all [ιE]
      have e1 : bU (place (ιE P q k) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = bU x q' :=
        funext fun i => ext_off _ _ (hoff i)
      have e2 : bV (place (ιE P q k) x (s, Sum.elim U 0, Sum.elim (cst3 v) 0)) q' = bV x q' :=
        funext fun i => ext_off _ _ (hoff i)
      simp only [e1, e2, Function.update_of_ne hq]
      exact hL.2.1 q'
  · by_cases hb : ∃ a, ιE P q k a = Sum.inr b
    · obtain ⟨a, ha⟩ := hb
      rcases a with j | j
      · simp [ιE] at ha
      · exact ⟨ext_at hι _ _ ha, ext_at hι _ _ ha⟩
    · have hb' : ∀ a, _ ≠ Sum.inr b := fun a ha => hb ⟨a, ha⟩
      exact ⟨(ext_off _ _ hb').trans (hL.2.2 b).1, (ext_off _ _ hb').trans (hL.2.2 b).2⟩

/-- **Writing two lifted blocks back by the `CNOT` gadget.** -/
theorem liftP_place2 {w : HV Q} {x : HV (PQ P)} (hL : LiftP w x) {a c : Q} (hac : a ≠ c) (l : L)
    (s : Bool) (Ua Uc : W3) (va vc : Bool) :
    LiftP (s, Function.update (Function.update w.2.1 a (par3 Ua)) c (par3 Uc),
        Function.update (Function.update w.2.2 a va) c vc)
      (place (ι2 P a c l) x (s, Sum.elim (Sum.elim Ua Uc) 0,
        Sum.elim (Sum.elim (cst3 va) (cst3 vc)) 0)) := by
  have hι := ι2_injective P hac l
  set y : HV GQ2 := (s, Sum.elim (Sum.elim Ua Uc) 0, Sum.elim (Sum.elim (cst3 va) (cst3 vc)) 0)
  refine ⟨rfl, fun q' => ?_, fun b => ?_⟩
  · by_cases hqa : q' = a
    · subst hqa
      have e1 : bU (place (ι2 P q' c l) x y) q' = Ua :=
        funext fun i => ext_at hι _ _ (a := Sum.inl (Sum.inl i)) rfl
      have e2 : bV (place (ι2 P q' c l) x y) q' = cst3 va :=
        funext fun i => ext_at hι _ _ (a := Sum.inl (Sum.inl i)) rfl
      simp [e1, e2, Function.update_of_ne hac]
    · by_cases hqc : q' = c
      · subst hqc
        have e1 : bU (place (ι2 P a q' l) x y) q' = Uc :=
          funext fun i => ext_at hι _ _ (a := Sum.inl (Sum.inr i)) rfl
        have e2 : bV (place (ι2 P a q' l) x y) q' = cst3 vc :=
          funext fun i => ext_at hι _ _ (a := Sum.inl (Sum.inr i)) rfl
        simp [e1, e2]
      · have hoff : ∀ i g, ι2 P a c l g ≠ Sum.inl (q', i) := fun i g h => by
          rcases g with (j | j) | j <;> simp_all [ι2]
        have e1 : bU (place (ι2 P a c l) x y) q' = bU x q' :=
          funext fun i => ext_off _ _ (hoff i)
        have e2 : bV (place (ι2 P a c l) x y) q' = bV x q' :=
          funext fun i => ext_off _ _ (hoff i)
        simp only [e1, e2, Function.update_of_ne hqa, Function.update_of_ne hqc]
        exact hL.2.1 q'
  · by_cases hb : ∃ g, ι2 P a c l g = Sum.inr b
    · obtain ⟨g, hg⟩ := hb
      rcases g with (j | j) | j
      · simp [ι2] at hg
      · simp [ι2] at hg
      · exact ⟨ext_at hι _ _ hg, ext_at hι _ _ hg⟩
    · have hb' : ∀ a, _ ≠ Sum.inr b := fun a ha => hb ⟨a, ha⟩
      exact ⟨(ext_off _ _ hb').trans (hL.2.2 b).1, (ext_off _ _ hb').trans (hL.2.2 b).2⟩

/-- The decoded character of `D` at `l`: the parity of the character on the transversal `X`
measurement, or the character on the parity ancilla of the `Z` measurement. -/
def aOf (P : List (L × Op Q)) (β : L → Bool) (c : PSite P → Bool) (l : L) : Bool :=
  if β l then par3 (gRec P l c) else c (pg P l 6)

/-- **An admissible character** of the records of `PFT(D)`: even parity on the measurements of
every EC gadget. -/
def Adm (P : List (L × Op Q)) (c : PSite P → Bool) : Prop :=
  ∀ k : Lnk P, par3 (ecRec P k c) = false

theorem liftO_none : LiftO (P := P) none none := trivial

theorem update_par3_add {u : Q → Bool} {q : Q} {U e : W3} (hU : par3 U = u q)
    (he : par3 e = false) : Function.update u q (par3 (U + e)) = u := by
  rw [par3_add, hU, he]
  simp

end Global

section GlobalF

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β : L → Bool)

theorem progL_mem {X : Type} {n : ℕ} {f : Fin n → Op X} {y : Fin n × Op X}
    (hy : y ∈ progL f) : y = (y.1, f y.1) := by
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  rfl

/-- **The EC gadget of a link in the Heisenberg picture, with an admissible character**: it keeps
the lift of the same operator of `D`. -/
theorem lift_ec (c : PSite P → Bool) (hc : Adm P c) (k : Lnk P) {w : HV Q} {x : HV (PQ P)}
    (hL : LiftP w x) : LiftO (some w)
      (hback (PhaseTower.ftBasis P β) (fun _ => false) c 0 (PhaseTower.ecProg P k) (some x)) := by
  have hι := ιE_injective P k.val.2 k
  rw [PhaseTower.ecProg, hback_place' hι]
  have hb : PhaseTower.ftBasis P β ∘ pe P k = ecBasisL := rfl
  have hm : hback ecBasisL ((fun _ => false) ∘ pe P k) (c ∘ pe P k) 0 (progL ecOpL)
      (some (restr (ιE P k.val.2 k) x)) = hback ecBasisL (fun _ => false) (ecCh (ecRec P k c)) 0
        (progL ecOpL) (some (restr (ιE P k.val.2 k) x)) := by
    refine hback_mask _ _ 0 (fun y hy hmeas => ?_) _
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    fin_cases g <;> simp [ecOpL, isMeas] at hmeas <;> rfl
  rw [hb, hm, restr_ιE hL, ec_local, hc k]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
  have h := liftP_placeE hL k.val.2 k w.1 (bU x k.val.2 + ecRec P k c) (w.2.2 k.val.2)
  rwa [update_par3_add (hL.2.1 k.val.2).1 (hc k), Function.update_eq_self] at h

/-- The EC gadgets of the outgoing links of `l` keep lifts. -/
theorem lift_ecs (c : PSite P → Bool) (hc : Adm P c) (l : L) :
    ∀ (qs : List Q) {W : HW Q} {X : HW (PQ P)}, LiftO W X →
      LiftO W (hback (PhaseTower.ftBasis P β) (fun _ => false) c 0 (PhaseTower.ecsOf P l qs) X)
  | [], _, _, h => h
  | q :: qs, W, X, h => by
    have e : PhaseTower.ecsOf P l (q :: qs) = (if hk : BitTower.IsLink (skel P) (l, q) then
        PhaseTower.ecProg P ⟨(l, q), hk⟩ else []) ++ PhaseTower.ecsOf P l qs := rfl
    rw [e, hback_append]
    have ih := lift_ecs c hc l qs h
    generalize hback (PhaseTower.ftBasis P β) (fun _ => false) c 0 (PhaseTower.ecsOf P l qs) X =
      Y at ih
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hk]
      rcases W with _ | w <;> rcases Y with _ | y
      · simp [hback_none, LiftO]
      · exact ih.elim
      · exact ih.elim
      · exact lift_ec β c hc _ ih
    · rw [dite_eq_right hk]
      exact ih

omit [Fintype Q] [Fintype L] in
theorem liftP_congr {w w' : HV Q} {x : HV (PQ P)} (h : LiftP w x) (e : w = w') : LiftP w' x :=
  e ▸ h

theorem hback_noMeas {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (f : Fin n → Op X)
    (hf : ∀ g, isMeas (f g) = false) (b had a a' : Fin n → Bool) (W : HW X) :
    hback b had a 0 (progL f) W = hback b had a' 0 (progL f) W :=
  hback_mask _ _ 0 (fun y hy hm => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    simp [hf] at hm) W

theorem prep_noMeas : ∀ (b : Bool) (g : Fin 7), isMeas (prepOpL b g) = false := by decide

theorem wait_noMeas : ∀ g : Fin 7, isMeas (waitOpL g) = false := by decide

theorem cnot_noMeas : ∀ g : Fin 7, isMeas (cnotOpL g) = false := by decide

omit [Fintype Q] [Fintype L] in
theorem zero_eq_elim (s : Bool) :
    ((s, 0, 0) : HV GQ1) = (s, Sum.elim (0 : W3) 0, Sum.elim (cst3 false) 0) :=
  Prod.ext rfl (Prod.ext (funext fun g => by cases g <;> rfl) (funext fun g => by cases g <;> rfl))

/-- **The gadget of a location in the Heisenberg picture**: it maps the lift of an operator of
`D` to the lift of its backward evolution through the location, with the decoded character. -/
theorem lift_gad (c : PSite P → Bool) (l : L) (op : Op Q) {w : HV Q} {x : HV (PQ P)}
    (hL : LiftP w x) : LiftO (hbase (β l) false (aOf P β c l) op w)
      (hback (PhaseTower.ftBasis P β) (fun _ => false) c 0 (PhaseTower.gadProg P l (β l) op)
        (some x)) := by
  obtain ⟨s, u, v⟩ := w
  have hb : PhaseTower.ftBasis P β ∘ pg P l = gBasis (β l) := rfl
  have hh : ((fun _ => false) ∘ pg P l : Fin 7 → Bool) = fun _ => false := rfl
  cases op with
  | prep q =>
    rw [PhaseTower.gadProg, hback_place' (ι1_injective P q l), hb, hh,
      hback_noMeas _ (prep_noMeas (β l)) _ _ _ (fun _ => false), restr_ι1 hL]
    dsimp only
    rw [prep_local]
    have hu : par3 (bU x q) = u q := (hL.2.1 q).1
    have h0 := liftP_place1 hL q l s 0 false
    rw [← zero_eq_elim] at h0
    cases β l
    · cases hq : u q
      · simp only [hbase, hu, hq, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        refine liftP_congr h0 (Prod.ext rfl (Prod.ext ?_ rfl))
        change Function.update u q false = u
        rw [← hq, Function.update_eq_self]
      · simp [hbase, hu, hq, LiftO]
    · cases hq : v q
      · simp only [hbase, hq, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        refine liftP_congr h0 (Prod.ext rfl (Prod.ext rfl ?_))
        change Function.update v q false = v
        rw [← hq, Function.update_eq_self]
      · simp [hbase, hq, LiftO]
  | meas q =>
    rw [PhaseTower.gadProg, hback_place' (ι1_injective P q l), hb, hh]
    have hm : hback (gBasis (β l)) (fun _ => false) (c ∘ pg P l) 0
        (progL (measOpL (β l))) (some (restr (ι1 P q l) x)) =
        hback (gBasis (β l)) (fun _ => false) (gCh (gRec P l c) (c (pg P l 6))) 0
          (progL (measOpL (β l))) (some (restr (ι1 P q l) x)) := by
      refine hback_mask _ _ 0 (fun y hy hmeas => ?_) _
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      cases hβ : β l <;> simp only [hβ] at hmeas <;> fin_cases g <;>
        simp [measOpL, isMeas] at hmeas <;> rfl
    rw [hm, restr_ι1 hL]
    dsimp only
    rw [meas_local]
    have hu : par3 (bU x q) = u q := (hL.2.1 q).1
    cases hβ : β l
    · cases hq : u q
      · simp only [hbase, hu, hq, aOf, hβ, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        refine liftP_congr (liftP_place1 hL q l s (bU x q) (v q + c (pg P l 6)))
          (Prod.ext rfl (Prod.ext ?_ rfl))
        change Function.update u q (par3 (bU x q)) = u
        rw [hu, Function.update_eq_self]
      · simp [hbase, hu, hq, LiftO]
    · cases hq : v q
      · simp only [hbase, hq, aOf, hβ, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        refine liftP_congr (liftP_place1 hL q l s (bU x q + gRec P l c) false)
          (Prod.ext rfl (Prod.ext ?_ ?_))
        · change Function.update u q (par3 (bU x q + gRec P l c)) =
            Function.update u q (u q + par3 (gRec P l c))
          rw [par3_add, hu]
        · change Function.update v q false = v
          rw [← hq, Function.update_eq_self]
      · simp [hbase, hq, LiftO]
  | wait q =>
    rw [PhaseTower.gadProg, hback_place' (ι1_injective P q l), hb, hh,
      hback_noMeas _ wait_noMeas _ _ _ (fun _ => false), restr_ι1 hL]
    dsimp only
    rw [wait_local, Option.map_some]
    refine liftP_congr (liftP_place1 hL q l s (bU x q) (v q)) ?_
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by rw [(hL.2.1 q).1, Function.update_eq_self], Function.update_eq_self _ _⟩
  | cnot a t hat =>
    rw [PhaseTower.gadProg, hback_place' (ι2_injective P hat l), hb, hh,
      hback_noMeas _ cnot_noMeas _ _ _ (fun _ => false), restr_ι2 hL]
    dsimp only
    rw [cnot_local]
    have ha : par3 (bU x a) = u a := (hL.2.1 a).1
    have ht : par3 (bU x t) = u t := (hL.2.1 t).1
    cases β l
    · simp only [hbase, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      refine liftP_congr (liftP_place2 hL hat l s _ _ _ _) ?_
      simp only [Prod.mk.injEq, true_and]
      refine ⟨funext fun q' => ?_, funext fun q' => ?_⟩
      · by_cases h1 : q' = t
        · subst h1; simp [par3_add, ha, ht]
        · by_cases h2 : q' = a
          · subst h2; simp [h1, ha]
          · simp [h1, h2]
      · by_cases h1 : q' = t
        · subst h1; simp [Ne.symm hat]
        · by_cases h2 : q' = a
          · subst h2; simp [h1]
          · simp [h1, h2]
    · simp only [hbase, ↓reduceIte, Option.map_some]
      refine liftP_congr (liftP_place2 hL hat l s _ _ _ _) ?_
      simp only [Prod.mk.injEq, true_and]
      refine ⟨funext fun q' => ?_, funext fun q' => ?_⟩
      · by_cases h1 : q' = t
        · subst h1; simp [Ne.symm hat, ht]
        · by_cases h2 : q' = a
          · subst h2; simp [h1, par3_add, ha, ht]
          · simp [h1, h2]
      · by_cases h1 : q' = t
        · subst h1; simp
        · by_cases h2 : q' = a
          · subst h2; simp [h1]
          · simp [h1]

/-- **The block of a location in the Heisenberg picture** (its gadget and the EC gadgets of its
outgoing links), with an admissible character. -/
theorem lift_block (c : PSite P → Bool) (hc : Adm P c) (y : L × Op Q) {W : HW Q}
    {X : HW (PQ P)} (h : LiftO W X) :
    LiftO (W.bind (hstep (β y.1) false (aOf P β c y.1) y.2 0))
      (hback (PhaseTower.ftBasis P β) (fun _ => false) c 0 (PhaseTower.blockProg P β y) X) := by
  rw [PhaseTower.blockProg, hback_append]
  have h1 := lift_ecs β c hc y.1 y.2.supp h
  generalize hback (PhaseTower.ftBasis P β) (fun _ => false) c 0
    (PhaseTower.ecsOf P y.1 y.2.supp) X = Y at h1
  rcases W with _ | w <;> rcases Y with _ | x
  · simp [hback_none, LiftO]
  · exact h1.elim
  · exact h1.elim
  · rw [Option.bind_some, hstep_zero]
    exact lift_gad β c y.1 y.2 h1

/-- **The ideal simulation in the Heisenberg picture**: along any list of locations, the backward
evolution of the identity through their blocks in `PFT(D)` with an admissible character `c` lifts
that through the locations with the decoded character. -/
theorem lift_suffix (c : PSite P → Bool) (hc : Adm P c) : ∀ R : List (L × Op Q),
    LiftO (hback β (fun _ => false) (aOf P β c) 0 R (some (false, 0, 0)))
      (hback (PhaseTower.ftBasis P β) (fun _ => false) c 0
        (R.flatMap (PhaseTower.blockProg P β)) (some (false, 0, 0)))
  | [] => ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | y :: R => by
    rw [List.flatMap_cons, hback_append, hback_cons]
    exact lift_block β c hc y (lift_suffix c hc R)

end GlobalF

/-! ### `PFT(D)` on an encoded input: the ideal part -/

section Ideal

variable {Out : Type}

/-- **A CSS circuit of `STower`**: no Hadamard and no phase location. -/
def IsCSS (D : STower.Circuit Out) : Prop := ∀ l, D.had l = false ∧ D.ph l = false

/-- **The phase-code simulation `PFT(D)` as a circuit of `STower`**: the CSS circuit
`PhaseTower.pft` with no Hadamard or phase location. -/
noncomputable def spft (D : STower.Circuit Out) : STower.Circuit Out where
  toHCircuit := { toCircuit := pft D.toHCircuit.toCircuit, had := fun _ => false }
  ph := fun _ => false
  dg := fun _ => false

theorem isCSS_spft (D : STower.Circuit Out) : IsCSS (spft D) := fun _ => ⟨rfl, rfl⟩

/-- **The encoded input of `PFT(D)`**: the input of `D` encoded block by block in the phase
code, with the ancillas in `|0⟩`. -/
noncomputable def encIn (D : STower.Circuit Out) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) :
    Matrix ((spft D).Q → F2) ((spft D).Q → F2) ℂ :=
  encode D.prog ρ

theorem isDensity_encIn (D : STower.Circuit Out) {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hρ : MTower.IsDensity ρ) : MTower.IsDensity (encIn D ρ) :=
  isDensity_encode hρ

/-- The Heisenberg evolution of the identity through a CSS circuit is that of `HTower`. -/
theorem heis_css (D : STower.Circuit Out) (hD : IsCSS D) (a : D.L → Bool) :
    D.heis 0 a =
      STower.liftW 0 (hback D.basis (fun _ => false) a 0 D.prog (some (false, 0, 0))) := by
  have hh : D.had = fun _ => false := funext fun l => (hD l).1
  rw [STower.Circuit.heis, ← hh,
    ← STower.sback_liftW _ _ _ _ _ _ _ (fun y _ => (hD y.1).2)]
  rfl

/-- **The ideal simulation in the Heisenberg picture, on an encoded input** (Lemma 14.5 for the
phase code, ideal part): for every admissible character `c` of the records of `PFT(D)`, the
expectation on the encoded input of the Heisenberg evolution of the identity through `PFT(D)` is
the expectation on the input of that through `D` with the decoded character. -/
theorem heisI_pft (D : STower.Circuit Out) (hD : IsCSS D) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (c : (spft D).L → Bool) (hc : Adm D.prog c) :
    trace (encIn D ρ * STower.pmatO ((spft D).heis 0 c)) =
      trace (ρ * STower.pmatO (D.heis 0 (aOf D.prog D.basis c))) := by
  rw [heis_css _ (isCSS_spft D), heis_css D hD, STower.pmatO_liftW, STower.pmatO_liftW,
    AddChar.map_zero_eq_one, one_smul, one_smul]
  exact trace_encode_hmatO ρ (lift_suffix D.basis c hc D.prog)

/-- **The ideal statistics of `PFT(D)` on an encoded input, decoded.** -/
theorem fhatI_pft (D : STower.Circuit Out) (hD : IsCSS D) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (c : (spft D).L → Bool) (hc : Adm D.prog c) :
    fhat (MTower.recDistI (spft D) (encIn D ρ) 0) c =
      fhat (MTower.recDistI D ρ 0) (aOf D.prog D.basis c) := by
  rw [MTower.fourier_recDistI, MTower.fourier_recDistI, heisI_pft D hD ρ c hc]

/-- An admissible character with decoded character `0` vanishes on every ideal record of
`PFT(D)` on an encoded input. -/
theorem dot_of_supportI (D : STower.Circuit Out) (hD : IsCSS D)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) (c : (spft D).L → Bool)
    (hc : Adm D.prog c) (ha : aOf D.prog D.basis c = fun _ => false) (r : (spft D).L → Bool)
    (hr : MTower.recDistI (spft D) (encIn D ρ) 0 r ≠ 0) : c ⬝ᵥ r = false := by
  have h1 := fhatI_pft D hD ρ c hc
  rw [ha] at h1
  have h2 : fhat (MTower.recDistI D ρ 0) (fun _ => false) = 1 := by
    rw [← MTower.sum_recDistI_eq_one D hρ 0]
    simp [fhat, chiR]
  have hρ' := isDensity_encIn D hρ
  have hsum : ∑ r', MTower.recDistI (spft D) (encIn D ρ) 0 r' * (1 - chiR c r') = 0 := by
    have := MTower.sum_recDistI_eq_one (spft D) hρ' 0
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, ← fhat, h1, h2, sub_self]
  have hnn : ∀ r', 0 ≤ MTower.recDistI (spft D) (encIn D ρ) 0 r' * (1 - chiR c r') := by
    intro r'
    refine mul_nonneg (MTower.recDistI_nonneg (spft D) hρ'.psd 0 r') ?_
    rcases chiR_pm c r' with h | h <;> rw [h] <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hnn r').mp hsum r (Finset.mem_univ r)
  have hchi : chiR c r = 1 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hr
    · linarith
  exact (chiR_eq_one_iff c r).mp hchi

end Ideal

/-! ### The records of `PFT(D)`: checks, validity and the decoder -/

section Records

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The check of the word `w` on the records at the sites `g`. -/
def chk (g : Fin 3 → PSite P) (w : W3) : PSite P → Bool :=
  fun s => decide (∃ i, g i = s ∧ w i = true)

theorem chk_apply {g : Fin 3 → PSite P} (hg : Function.Injective g) (w : W3) (i : Fin 3) :
    chk g w (g i) = w i := by
  unfold chk
  cases h : w i
  · rw [decide_eq_false_iff_not]
    rintro ⟨j, hj, hw⟩
    rw [hg hj, h] at hw
    exact Bool.false_ne_true hw
  · exact decide_eq_true ⟨i, rfl, h⟩

theorem chk_off (g : Fin 3 → PSite P) (w : W3) {s : PSite P} (hs : ∀ i, g i ≠ s) :
    chk g w s = false :=
  decide_eq_false fun ⟨i, hi, _⟩ => hs i hi

theorem ecM_injective : Function.Injective ecM := by decide

theorem tl_injective : Function.Injective tl := by decide

theorem ecRec_chkE (k₀ k : Lnk P) (w : W3) :
    ecRec P k (chk (fun i => pe P k₀ (ecM i)) w) = if k = k₀ then w else 0 := by
  funext i
  split_ifs with h
  · subst h
    exact chk_apply ((pe_injective P k).comp ecM_injective) w i
  · exact chk_off _ w fun j hj =>
      h (DagExRec.Site.ec_injective2 (Lg := fun _ : L => Fin 7) hj).1.symm

theorem chkE_gad (k₀ : Lnk P) (w : W3) (l : L) (g : Fin 7) :
    chk (fun i => pe P k₀ (ecM i)) w (pg P l g) = false :=
  chk_off _ w fun _ => DagExRec.Site.ec_ne_gad _ _ _ _

theorem ecRec_chkG (l₀ : L) (w : W3) (k : Lnk P) :
    ecRec P k (chk (fun i => pg P l₀ (tl i)) w) = 0 :=
  funext fun _ => chk_off _ w fun _ h => DagExRec.Site.ec_ne_gad _ _ _ _ h.symm

theorem gRec_chkG (l₀ l : L) (w : W3) :
    gRec P l (chk (fun i => pg P l₀ (tl i)) w) = if l = l₀ then w else 0 := by
  funext i
  split_ifs with h
  · subst h
    exact chk_apply ((pg_injective P l).comp tl_injective) w i
  · exact chk_off _ w fun j hj => h (congrArg Sigma.fst (Sum.inr_injective hj)).symm

theorem chkG_six (l₀ l : L) (w : W3) : chk (fun i => pg P l₀ (tl i)) w (pg P l 6) = false := by
  refine chk_off _ w fun j hj => ?_
  have h1 : l₀ = l := congrArg Sigma.fst (Sum.inr_injective hj)
  subst h1
  have h2 := pg_injective P l₀ hj
  clear hj
  revert h2
  revert j
  decide

theorem adm_chkE (β : L → Bool) (k₀ : Lnk P) {w : W3} (hw : par3 w = false) :
    Adm P (chk (fun i => pe P k₀ (ecM i)) w) ∧
      aOf P β (chk (fun i => pe P k₀ (ecM i)) w) = fun _ => false := by
  refine ⟨fun k => ?_, funext fun l => ?_⟩
  · rw [ecRec_chkE]
    split_ifs
    exacts [hw, rfl]
  · have hg : gRec P l (chk (fun i => pe P k₀ (ecM i)) w) = 0 :=
      funext fun i => chkE_gad k₀ w l (tl i)
    simp only [aOf, hg, chkE_gad]
    split_ifs <;> rfl

theorem adm_chkG (β : L → Bool) (l₀ : L) {w : W3} (hw : par3 w = false) :
    Adm P (chk (fun i => pg P l₀ (tl i)) w) ∧
      aOf P β (chk (fun i => pg P l₀ (tl i)) w) = fun _ => false := by
  refine ⟨fun k => by rw [ecRec_chkG]; rfl, funext fun l => ?_⟩
  simp only [aOf, gRec_chkG, chkG_six]
  split_ifs <;> first | rfl | exact hw

theorem w3_const : ∀ w : W3, w 0 + w 1 = false → w 1 + w 2 = false → w = cst3 (w 0) := by
  decide

/-- **Valid records**: every EC gadget and every transversal part of a gadget records a constant
word (as the ideal records do). -/
def ValidR (P : List (L × Op Q)) (r : PSite P → Bool) : Prop :=
  (∀ k, ∃ b, ecRec P k r = cst3 b) ∧ ∀ l, ∃ b, gRec P l r = cst3 b

variable [Fintype Q] [Fintype L]

theorem dot_chk {g : Fin 3 → PSite P} (hg : Function.Injective g) (w : W3)
    (r : PSite P → Bool) : chk g w ⬝ᵥ r = w ⬝ᵥ fun i => r (g i) :=
  dot_group g hg _ r w (chk_apply hg w) fun _ hs => chk_off g w fun i h => hs i h.symm

theorem dot_110 : ∀ v : W3, (![true, true, false] : W3) ⬝ᵥ v = v 0 + v 1 := by decide

theorem dot_011 : ∀ v : W3, (![false, true, true] : W3) ⬝ᵥ v = v 1 + v 2 := by decide

end Records

section Decoder

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

variable (P) in
/-- **The decoded record of `PFT(D)`**: the `X` measurements of `D` from the Z picture, the `Z`
measurements from the X picture (the readout of `PhaseTower.pft` reads `D` on it). -/
def decR (β : L → Bool) (r : PSite P → Bool) : L → Bool := fun l =>
  if β l then (PhaseTower.trackZ P β (PhaseTower.mask P (PhaseTower.ftBasis P β) true r)).reg l
  else PhaseTower.trackX P β (PhaseTower.mask P (PhaseTower.ftBasis P β) false r) l

variable (P) in
/-- **The linear decoder of valid records**: the parity of the transversal `X` measurement, or
the record of the parity ancilla of the `Z` measurement. -/
def tm (β : L → Bool) (r : PSite P → Bool) : L → Bool := fun l =>
  isMeasAt P l && (if β l then par3 (gRec P l r) else r (pg P l 6))

theorem trEcsZ_zero (l : L) {r : PSite P → Bool} (hr : ∀ k, ValidEC k r) (R : L → Bool) :
    ∀ qs : List Q, PhaseTower.trEcsZ P l r ⟨0, R⟩ qs = ⟨0, R⟩
  | [] => rfl
  | q :: qs => by
    have e : PhaseTower.trEcsZ P l r ⟨0, R⟩ (q :: qs) = PhaseTower.trEcsZ P l r
        (if hk : BitTower.IsLink (skel P) (l, q) then PhaseTower.trECZ P ⟨(l, q), hk⟩ r ⟨0, R⟩
          else ⟨0, R⟩) qs := rfl
    rw [e]
    split_ifs with hk
    · obtain ⟨b, hb⟩ := hr ⟨(l, q), hk⟩
      have h : PhaseTower.trECZ P ⟨(l, q), hk⟩ r ⟨0, R⟩ = ⟨0, R⟩ := by
        simp [PhaseTower.trECZ, hb, cw3_cst3]
      rw [h]
      exact trEcsZ_zero l hr R qs
    · exact trEcsZ_zero l hr R qs

/-- **The decoder of the Z picture on records with valid EC gadgets**: the frame estimate stays
`0`, and every `X` measurement decodes the majority of its record. -/
theorem foldZ (β : L → Bool) {r : PSite P → Bool} (hr : ∀ k, ValidEC k r) :
    ∀ (xs : List (L × Op Q)) (R : L → Bool), xs.foldl (PhaseTower.trStepZ P β r) ⟨0, R⟩ =
      ⟨0, fun l => if isMeasAt xs l && β l then maj3 (gRec P l r) else R l⟩
  | [], R => by simp [isMeasAt]
  | (l₀, op) :: xs, R => by
    have hg : PhaseTower.trGadZ P (β l₀) l₀ r ⟨0, R⟩ op = ⟨0, if isMeas op && β l₀ then
        Function.update R l₀ (maj3 (gRec P l₀ r)) else R⟩ := by
      cases op <;> cases hb : β l₀ <;> simp [PhaseTower.trGadZ, isMeas]
    rw [List.foldl_cons, PhaseTower.trStepZ, hg, trEcsZ_zero l₀ hr, foldZ β hr xs]
    congr 1
    funext l
    change (if isMeasAt xs l && β l then _ else _) =
      (if ((decide (l₀ = l) && isMeas op) || isMeasAt xs l) && β l then _ else _)
    by_cases h : l₀ = l
    · subst h
      cases isMeasAt xs l₀ <;> cases isMeas op <;> cases β l₀ <;> simp
    · have e : (if isMeas op && β l₀ then Function.update R l₀ (maj3 (gRec P l₀ r)) else R) l =
          R l := by
        split_ifs <;> simp [Function.update_of_ne (Ne.symm h)]
      rw [e, decide_eq_false h, Bool.false_and, Bool.false_or]

/-- **The decoder of the X picture**: every `Z` measurement reads the record of its parity
ancilla. -/
theorem foldX (β : L → Bool) (r : PSite P → Bool) :
    ∀ (xs : List (L × Op Q)) (R : L → Bool), xs.foldl (PhaseTower.trStepX P β r) R =
      fun l => if isMeasAt xs l && !β l then r (pg P l 6) else R l
  | [], R => by simp [isMeasAt]
  | (l₀, op) :: xs, R => by
    have hg : PhaseTower.trStepX P β r R (l₀, op) = if isMeas op && !β l₀ then
        Function.update R l₀ (r (pg P l₀ 6)) else R := by
      cases op <;> cases hb : β l₀ <;> simp [PhaseTower.trStepX, PhaseTower.trGadX, isMeas, hb]
    rw [List.foldl_cons, hg, foldX β r xs]
    funext l
    change (if isMeasAt xs l && !β l then _ else _) =
      (if ((decide (l₀ = l) && isMeas op) || isMeasAt xs l) && !β l then _ else _)
    by_cases h : l₀ = l
    · subst h
      cases isMeasAt xs l₀ <;> cases isMeas op <;> cases β l₀ <;> simp
    · have e : (if isMeas op && !β l₀ then Function.update R l₀ (r (pg P l₀ 6)) else R) l =
          R l := by
        split_ifs <;> simp [Function.update_of_ne (Ne.symm h)]
      rw [e, decide_eq_false h, Bool.false_and, Bool.false_or]

theorem ecRec_mask (β : L → Bool) (k : Lnk P) (r : PSite P → Bool) :
    ecRec P k (PhaseTower.mask P (PhaseTower.ftBasis P β) true r) = ecRec P k r :=
  funext fun i => by fin_cases i <;> rfl

theorem gRec_mask {β : L → Bool} {l : L} (hβ : β l = true) (r : PSite P → Bool) :
    gRec P l (PhaseTower.mask P (PhaseTower.ftBasis P β) true r) = gRec P l r :=
  funext fun i => by
    fin_cases i <;> simp [gRec, PhaseTower.mask, PhaseTower.ftBasis, gBasis, hβ, tl, pg,
      DagExRec.Site.gad]

theorem mask_six {β : L → Bool} {l : L} (hβ : β l = false) (r : PSite P → Bool) :
    PhaseTower.mask P (PhaseTower.ftBasis P β) false r (pg P l 6) = r (pg P l 6) := by
  simp [PhaseTower.mask, PhaseTower.ftBasis, gBasis, hβ, pg, DagExRec.Site.gad]

theorem bzero : (0 : Bool) = false := rfl

theorem par3_cst3 (b : Bool) : par3 (cst3 b) = b := by cases b <;> rfl

theorem validEC_mask (β : L → Bool) {r : PSite P → Bool} (hr : ValidR P r) (k : Lnk P) :
    ValidEC k (PhaseTower.mask P (PhaseTower.ftBasis P β) true r) := by
  obtain ⟨b, hb⟩ := hr.1 k
  exact ⟨b, (ecRec_mask β k r).trans hb⟩

/-- **On valid records the decoder is the linear decoder `tm`.** -/
theorem decR_valid (β : L → Bool) {r : PSite P → Bool} (hr : ValidR P r) :
    decR P β r = tm P β r := by
  funext l
  rw [decR, PhaseTower.trackZ, foldZ β (validEC_mask β hr), PhaseTower.trackX, foldX]
  simp only [tm]
  generalize isMeasAt P l = m
  cases hβ : β l
  · cases m <;> simp [mask_six hβ, bzero]
  · obtain ⟨b, hb⟩ := hr.2 l
    cases m <;> simp [gRec_mask hβ, hb, maj3_cst3, par3_cst3, bzero]

theorem validBlockZ_mask (β : L → Bool) {r : PSite P → Bool} (hr : ValidR P r)
    (x : L × Op Q) : ValidBlockZ β x (PhaseTower.mask P (PhaseTower.ftBasis P β) true r) := by
  refine ⟨?_, fun q _ hk => validEC_mask β hr _⟩
  obtain ⟨l, op⟩ := x
  cases op with
  | meas q =>
    intro hβ
    obtain ⟨b, hb⟩ := hr.2 l
    exact ⟨b, (gRec_mask hβ r).trans hb⟩
  | _ => trivial

/-- **The decoder is additive along valid records.** -/
theorem decR_add (β : L → Bool) (φ : PSite P → Bool) {r : PSite P → Bool} (hr : ValidR P r) :
    decR P β (r + φ) = tm P β r + decR P β φ := by
  rw [← decR_valid β hr]
  funext l
  simp only [decR, Pi.add_apply]
  rw [add_comm r φ, PhaseTower.mask_add, PhaseTower.mask_add,
    PhaseTower.trackZ_add _ _ fun x _ => validBlockZ_mask β hr x, PhaseTower.trackX_add]
  split_ifs <;> simp only [Pi.add_apply, add_comm]

variable (P) in
/-- The character of `PFT(D)` lifting the character `a` of the records of `D`: `a l` on the
transversal `X` measurement or on the parity ancilla of every measurement `l`. -/
def cOf (β : L → Bool) (a : L → Bool) : PSite P → Bool
  | Sum.inr ⟨l, g⟩ => a l && isMeasAt P l &&
      (if β l then decide (g = 2 ∨ g = 3 ∨ g = 4) else decide (g = 6))
  | _ => false

theorem adm_cOf (β : L → Bool) (a : L → Bool) :
    Adm P (cOf P β a) ∧ aOf P β (cOf P β a) = fun l => a l && isMeasAt P l := by
  refine ⟨fun k => rfl, funext fun l => ?_⟩
  cases hβ : β l <;>
    simp only [aOf, cOf, hβ, par3, gRec, tl, pg, DagExRec.Site.gad, Bool.false_eq_true,
      ↓reduceIte] <;>
    cases a l <;> cases isMeasAt P l <;> rfl

variable [Fintype Q] [Fintype L]

theorem cOf_dot (β : L → Bool) (a : L → Bool) (r : PSite P → Bool) :
    cOf P β a ⬝ᵥ r = a ⬝ᵥ tm P β r := by
  have hinj : Function.Injective (fun x : L × Fin 4 => pg P x.1 (![2, 3, 4, 6] x.2)) := by
    rintro ⟨l, i⟩ ⟨l', i'⟩ h
    have h1 : l = l' := congrArg Sigma.fst (Sum.inr_injective h)
    subst h1
    have h2 : (![2, 3, 4, 6] : Fin 4 → Fin 7) i = ![2, 3, 4, 6] i' := pg_injective P l h
    have : i = i' := by
      clear h
      revert h2
      revert i i'
      decide
    rw [this]
  rw [dot_group _ hinj _ r (fun x => a x.1 && isMeasAt P x.1 &&
    (if β x.1 then decide (x.2 ≠ 3) else decide (x.2 = 3))) (fun x => ?_) fun s hs => ?_]
  · unfold dotProduct
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fin.sum_univ_four]
    change (a l && isMeasAt P l && (if β l then decide ((0 : Fin 4) ≠ 3)
        else decide ((0 : Fin 4) = 3))) * r (pg P l 2) +
      (a l && isMeasAt P l && (if β l then decide ((1 : Fin 4) ≠ 3)
        else decide ((1 : Fin 4) = 3))) * r (pg P l 3) +
      (a l && isMeasAt P l && (if β l then decide ((2 : Fin 4) ≠ 3)
        else decide ((2 : Fin 4) = 3))) * r (pg P l 4) +
      (a l && isMeasAt P l && (if β l then decide ((3 : Fin 4) ≠ 3)
        else decide ((3 : Fin 4) = 3))) * r (pg P l 6) =
      a l * (isMeasAt P l && (if β l then r (pg P l 2) + r (pg P l 3) + r (pg P l 4)
        else r (pg P l 6)))
    generalize r (pg P l 2) = x2
    generalize r (pg P l 3) = x3
    generalize r (pg P l 4) = x4
    generalize r (pg P l 6) = x6
    cases a l <;> cases isMeasAt P l <;> cases β l <;> revert x2 x3 x4 x6 <;> decide
  · obtain ⟨l, j⟩ := x
    change cOf P β a (Sum.inr ⟨l, ![2, 3, 4, 6] j⟩) = _
    simp only [cOf]
    fin_cases j <;> cases β l <;> rfl
  · rcases s with ⟨k, e⟩ | ⟨l, g⟩
    · rfl
    · have h0 : g ≠ 2 := fun h => hs (l, 0) (by rw [h]; rfl)
      have h1 : g ≠ 3 := fun h => hs (l, 1) (by rw [h]; rfl)
      have h2 : g ≠ 4 := fun h => hs (l, 2) (by rw [h]; rfl)
      have h3 : g ≠ 6 := fun h => hs (l, 3) (by rw [h]; rfl)
      simp only [cOf]
      split_ifs <;> simp [h0, h1, h2, h3]

theorem chiR_tm (β : L → Bool) (a : L → Bool) (r : PSite P → Bool) :
    chiR a (tm P β r) = chiR (cOf P β a) r := by
  apply Complex.ofReal_injective
  rw [chiR_eq_sg, chiR_eq_sg, cOf_dot]

end Decoder

/-! ### Lemma 14.5 for the phase code on encoded inputs, in the Born rule -/

section Frame

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- A tape of fresh bits amounts to faults that act trivially (`HTower.gw`). -/
theorem run_tape (b : L → Bool) (P : List (L × Op Q)) (f G : L → PF) (w : L → Bool)
    (hG : ∀ x ∈ P, G x.1 = f x.1 + gw (b x.1) x.2 (w x.1)) (s : PSt Q L) :
    run b P G 0 s = run b P f w s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, run_cons, hG x List.mem_cons_self,
      ← step_gauge (b x.1) x.1 x.2 (f x.1) (w x.1) s]
    exact ih (fun y hy => hG y (List.mem_cons_of_mem _ hy)) _

theorem mask_crec {P : List (L × Op Q)} (bas : PSite P → Bool) (S : PSt (PQ P) (PSite P) ×
    PSt (PQ P) (PSite P)) (c : Bool) :
    PhaseTower.mask P bas c (crec bas S) =
      PhaseTower.mask P bas c (if c then S.2.r else S.1.r) := by
  funext s
  simp only [PhaseTower.mask, crec]
  cases c <;> cases h : bas s <;> simp

omit [DecidableEq Q] in
theorem gw_false (b : Bool) (op : Op Q) : gw b op false = 0 := by
  simp [gw]
  rfl

end Frame

section Main

variable {Out : Type}

/-- **The ideal records of `PFT(D)` on an encoded input are valid.** -/
theorem valid_of_supportI (D : STower.Circuit Out) (hD : IsCSS D)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) (r : (spft D).L → Bool)
    (hr : MTower.recDistI (spft D) (encIn D ρ) 0 r ≠ 0) : ValidR D.prog r := by
  have d := dot_of_supportI D hD hρ
  have hE : ∀ g : Fin 3 → PSite D.prog, Function.Injective g →
      (∀ w : W3, par3 w = false → Adm D.prog (chk g w) ∧
        aOf D.prog D.basis (chk g w) = fun _ => false) → ∃ b, (fun i => r (g i)) = cst3 b := by
    intro g hg ha
    have h1 := d _ (ha ![true, true, false] rfl).1 (ha ![true, true, false] rfl).2 r hr
    have h2 := d _ (ha ![false, true, true] rfl).1 (ha ![false, true, true] rfl).2 r hr
    have h1' := (dot_110 fun i => r (g i)).symm.trans ((dot_chk hg _ r).symm.trans h1)
    have h2' := (dot_011 fun i => r (g i)).symm.trans ((dot_chk hg _ r).symm.trans h2)
    exact ⟨_, w3_const _ h1' h2'⟩
  exact ⟨fun k => hE _ ((pe_injective _ k).comp ecM_injective) fun w hw => adm_chkE D.basis k hw,
    fun l => hE _ ((pg_injective _ l).comp tl_injective) fun w hw => adm_chkG D.basis l hw⟩

/-- **The decoded ideal records of `PFT(D)` on the encoded input have the ideal record
distribution of `D` on the input.** -/
theorem pushI_pft (D : STower.Circuit Out) (hD : IsCSS D) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) :
    (fun m => ∑ r, if tm D.prog D.basis r = m then MTower.recDistI (spft D) (encIn D ρ) 0 r
      else 0) = MTower.recDistI D ρ 0 := by
  refine eq_of_fhat_eq fun a => ?_
  have e1 : fhat (fun m => ∑ r, if tm D.prog D.basis r = m then
      MTower.recDistI (spft D) (encIn D ρ) 0 r else 0) a =
      fhat (MTower.recDistI (spft D) (encIn D ρ) 0) (cOf D.prog D.basis a) := by
    simp only [fhat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (tm D.prog D.basis r)]
    · simp only [↓reduceIte]
      congr 1
      exact chiR_tm D.basis a r
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  rw [e1, fhatI_pft D hD ρ _ (adm_cOf D.basis a).1, (adm_cOf D.basis a).2]
  exact MTower.fhat_maskI D ρ 0 fun x hx hm => by
    rw [isMeasAt_of_mem D.nodup (l := x.1) (op := x.2) hx, hm, Bool.and_true]

theorem frec_css (D : STower.Circuit Out) (hD : IsCSS D) (G : D.L → Fault) :
    D.frec G = crec D.basis (run D.basis D.prog (fun l => (G l).1) 0 0,
      run (fun l => !D.basis l) D.prog (fun l => (G l).2) 0 0) := by
  rw [STower.Circuit.frec, STower.frun_noPh _ _ _ _ _ fun y _ => (hD y.1).2,
    frun_css _ _ _ _ fun y _ => (hD y.1).1]
  rfl

/-- **The frame of `PFT(D)` decodes to a frame of `D`** (Lemma 14.5 for the Pauli frames of the
phase code): with at most one phase fault and no other fault in every good extended rectangle,
the decoded record of the Pauli frame of `PFT(D)` is the record of the Pauli frame of `D` with
faults that are trivial (`gaugeF`) at the good locations. -/
theorem frame_simP (D : STower.Circuit Out) (hD : IsCSS D) {B : Finset D.L}
    {F : (spft D).L → Fault} (hZ : GoodZ D.nodup B fun s => (F s).2)
    (hX : GoodX D.nodup B fun s => (F s).1) :
    ∃ G : D.L → Fault, (∀ x ∈ D.prog, x.1 ∉ B → ∃ b, G x.1 = gaugeF (D.basis x.1) x.2 b) ∧
      D.frec G = decR D.prog D.basis ((spft D).frec F) := by
  obtain ⟨Gz, h, hGz, ez⟩ := sim_z D.nodup D.basis hZ
  obtain ⟨Gx, hGx, ex⟩ := sim_x D.nodup D.basis hX
  have hx : ∀ l, ∃ op, (l, op) ∈ D.prog := fun l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
    exact ⟨x.2, hx⟩
  choose op hop using hx
  have hop' : ∀ y ∈ D.prog, op y.1 = y.2 := fun y hy =>
    congrArg Prod.snd (List.inj_on_of_nodup_map D.nodup (hop y.1) hy rfl)
  have h0 : phT D.prog D.basis (0 : PSite D.prog → Bool) = 0 := (phHom D.prog D.basis).map_zero
  refine ⟨fun l => (Gx l, Gz l + gw (!D.basis l) (op l) (h l)), fun x hx hB => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := gw_gauge (D.basis x.1) x.2 false (h x.1)
    refine ⟨b, ?_⟩
    change (Gx x.1, Gz x.1 + gw (!D.basis x.1) (op x.1) (h x.1)) = _
    rw [← hb, hGx x.1 hB, hGz x.1 hB, hop' x hx, zero_add, gw_false]
  · have hS : (spft D).frec F = crec (PhaseTower.ftBasis D.prog D.basis)
        (run (PhaseTower.ftBasis D.prog D.basis) (PhaseTower.ftProg D.prog D.basis)
          (fun s => (F s).1) 0 0, run (fun s => !PhaseTower.ftBasis D.prog D.basis s)
            (PhaseTower.ftProg D.prog D.basis) (fun s => (F s).2) 0 0) :=
      frec_css (spft D) (isCSS_spft D) F
    rw [frec_css D hD, hS]
    funext l
    simp only [decR, mask_crec, Bool.false_eq_true, ↓reduceIte]
    simp only [crec]
    cases hβ : D.basis l
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Eq.trans ?_ (ex 0 l hβ).symm
      rw [h0]
    · simp only [↓reduceIte]
      refine Eq.trans ?_ (ez 0 l hβ).symm
      rw [h0, zero_add]
      exact congrArg (fun s : PSt D.Q D.L => s.r l) (run_tape _ _ _ _ _
        (fun x hx => by rw [hop' x hx]) 0)

variable [DecidableEq Out]

/-- **Lemma 14.5 for the phase code on encoded inputs, in the Born rule**: if every good
extended rectangle of `PFT(D)` carries at most one phase fault and no other fault, the
Born-rule outcome distribution of `PFT(D)` on the encoded input is that of `D` on the input with
Pauli faults at the bad locations only. -/
theorem bornLawI_pft (D : STower.Circuit Out) (hD : IsCSS D)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) {B : Finset D.L}
    {F : (spft D).L → Fault} (hZ : GoodZ D.nodup B fun s => (F s).2)
    (hX : GoodX D.nodup B fun s => (F s).1) :
    ∃ G : D.L → Fault, (∀ l, l ∉ B → G l = 0) ∧
      MTower.bornLawI D ρ G = MTower.bornLawI (spft D) (encIn D ρ) F := by
  obtain ⟨G, hG, hfr⟩ := frame_simP D hD hZ hX
  obtain ⟨G', hG', hd⟩ := MTower.exists_confinedI D ρ _ G hG
  refine ⟨G', hG', funext fun x => ?_⟩
  rw [MTower.bornLawI_eq, MTower.bornLawI_eq, hd, MTower.recDistI_shift (spft D) _ F,
    MTower.recDistI_shift D ρ G]
  set φ := (spft D).frec F
  set R : (D.L → Bool) → Prop := fun m => D.readout (m + D.frec G) = x
  have step1 : ∑ r, (if (spft D).readout r = x then
      MTower.recDistI (spft D) (encIn D ρ) 0 (r + φ) else 0) =
      ∑ r', if R (tm D.prog D.basis r') then MTower.recDistI (spft D) (encIn D ρ) 0 r'
        else 0 := by
    refine (Equiv.sum_comp (Equiv.addRight φ) _).symm.trans (Finset.sum_congr rfl fun r' _ => ?_)
    simp only [Equiv.coe_addRight]
    rw [add_assoc, bvec_add_self, add_zero]
    by_cases h0 : MTower.recDistI (spft D) (encIn D ρ) 0 r' = 0
    · simp [h0]
    · have hg := valid_of_supportI D hD hρ r' h0
      have hr : (spft D).readout (r' + φ) = D.readout (tm D.prog D.basis r' + D.frec G) := by
        change D.readout (decR D.prog D.basis (r' + φ)) = _
        exact congrArg D.readout ((decR_add D.basis φ hg).trans
          (congrArg (tm D.prog D.basis r' + ·) hfr.symm))
      simp only [hr, R]
  have step2 : ∑ r', (if R (tm D.prog D.basis r') then
      MTower.recDistI (spft D) (encIn D ρ) 0 r' else 0) =
      ∑ m, if R m then ∑ r', (if tm D.prog D.basis r' = m then
        MTower.recDistI (spft D) (encIn D ρ) 0 r' else 0) else 0 := by
    have e : ∀ m, (if R m then ∑ r', (if tm D.prog D.basis r' = m then
        MTower.recDistI (spft D) (encIn D ρ) 0 r' else 0) else 0) =
        ∑ r', if tm D.prog D.basis r' = m then (if R (tm D.prog D.basis r') then
          MTower.recDistI (spft D) (encIn D ρ) 0 r' else 0) else 0 := by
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
  have step3 : ∑ m, (if R m then MTower.recDistI D ρ 0 m else 0) =
      ∑ r, if D.readout r = x then MTower.recDistI D ρ 0 (r + D.frec G) else 0 := by
    refine ((Equiv.sum_comp (Equiv.addRight (D.frec G)) _).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_)).symm
    simp only [Equiv.coe_addRight, R, add_assoc, bvec_add_self, add_zero]
  have hp : ∀ m, ∑ r', (if tm D.prog D.basis r' = m then
      MTower.recDistI (spft D) (encIn D ρ) 0 r' else 0) = MTower.recDistI D ρ 0 m :=
    fun m => congrFun (pushI_pft D hD ρ) m
  rw [step1, step2]
  simp only [hp]
  exact step3.symm

end Main

/-! ### Biased noise: the level reduction on encoded inputs -/

section Reduction

open PhaseCodeThreshold

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **A circuit on the input `ρ` under biased noise**: the realizations of `CSSTower.biased` (a
phase fault at `l` if `inl l` is in the fault path, any Pauli fault if `inr l` is), with the
Born-rule outcome distribution on `ρ`. -/
noncomputable def ibiased (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (hρ : MTower.IsDensity ρ) : NoisyCircuit (C.L ⊕ C.L) Out where
  Real Φ := (CSSTower.biased C.toHCircuit.toCircuit).Real Φ
  out F := MTower.bornLawI C ρ F.val
  ideal := MTower.bornLawI C ρ 0
  isProbDist_out F := MTower.isProbDist_bornLawI C hρ F.val
  isProbDist_ideal := MTower.isProbDist_bornLawI C hρ 0
  out_empty F := by
    have : F.val = 0 := funext fun l => (F.property l).2 (notMem_empty _) (notMem_empty _)
    change MTower.bornLawI C ρ F.val = _
    rw [this]

/-- **Biased noise on `PFT(D)` on the encoded input reduces to Pauli noise on `D` on the input**
(Gottesman, Lemma 14.5 and Theorem 14.6 for the phase code, Born rule, any input): for a CSS
circuit `D` and any input density matrix `ρ`. The bad locations and the malignant sets (two phase
faults or one other fault in an extended rectangle of at most `51` locations) are those of
`PhaseTower.phaseReduction`. No location of `D` needs to act on prepared qubits. -/
noncomputable def phaseReductionI (D : STower.Circuit Out) (hD : IsCSS D)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    LevelReduction (ibiased (spft D) (encIn D ρ) (isDensity_encIn D hρ))
      (MTower.inoisy D ρ hρ) where
  bad := (phaseReduction D.toHCircuit.toCircuit).bad
  malignant := (phaseReduction D.toHCircuit.toCircuit).malignant
  sim {Φ} F := by
    obtain ⟨G, hG, h⟩ := bornLawI_pft D hD hρ (goodZ_of D.toHCircuit.toCircuit F)
      (goodX_of D.toHCircuit.toCircuit F)
    exact ⟨⟨G, hG⟩, h⟩
  exists_disjoint_witness := (phaseReduction D.toHCircuit.toCircuit).exists_disjoint_witness

theorem malignant_phaseReductionI (D : STower.Circuit Out) (hD : IsCSS D)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) (j : D.L) :
    (phaseReductionI D hD hρ).malignant j = PhaseCodeTower.exMal
      ((wir D.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j fun _ => false) 1 :=
  rfl

/-- **The rate of a location of `D` after the reduction** is at most
`p_b = C(51, 2) p_Z² + 51 p_X`. -/
theorem rate_phaseReductionI_le (D : STower.Circuit Out) (hD : IsCSS D)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (j : D.L) :
    (phaseReductionI D hD hρ).rate (biasedRate pZ pX) j ≤ failBound 51 1 pZ pX := by
  rw [LevelReduction.rate, malignant_phaseReductionI]
  exact PhaseCodeTower.sum_exMal_le _ 1 hZ hX
    (PhaseTower.card_exRec_le D.toHCircuit.toCircuit j _)

end Reduction

/-! ### The phase code under the Steane tower on encoded inputs -/

section Tower

open PhaseCodeThreshold

variable {Out : Type} [Fintype Out] [DecidableEq Out]

theorem ftHad_false {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    {h : L → Bool} (hh : ∀ l, h l = false) (s : CSSTower.Site P) : ftHad P h s = false := by
  unfold ftHad
  split
  · simp [isHAt, hh]
  · rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **The levels of the tower of a CSS circuit are CSS.** -/
theorem isCSS_towerI (C : STower.Circuit Out) (hC : IsCSS C) : ∀ l, IsCSS (MTower.towerI C l)
  | 0 => hC
  | l + 1 => fun s => ⟨ftHad_false (MTower.towerI C l).prog
    (fun j => (isCSS_towerI C hC l j).1) s,
    ftHad_false (MTower.towerI C l).prog (fun j => (isCSS_towerI C hC l j).2) s⟩

omit [Fintype Out] [DecidableEq Out] in
/-- **The bottom of the tower**: the phase-code simulation of the level `l` of the Steane tower
of `C` on encoded inputs. -/
noncomputable abbrev phaseTowerI (C : STower.Circuit Out) (l : ℕ) : STower.Circuit Out :=
  spft (MTower.towerI C l)

omit [Fintype Out] [DecidableEq Out] in
/-- **The input of the bottom of the tower**: the input of `C` encoded `l` times in the Steane
code, then once in the phase code. -/
noncomputable abbrev phaseInputI (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (l : ℕ) : Matrix ((phaseTowerI C l).Q → F2) ((phaseTowerI C l).Q → F2) ℂ :=
  encIn (MTower.towerI C l) (MTower.inputI C ρ l)

omit [Fintype Out] [DecidableEq Out] in
theorem isDensity_phaseInputI (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : MTower.IsDensity ρ) (l : ℕ) : MTower.IsDensity (phaseInputI C ρ l) :=
  isDensity_encIn _ (MTower.isDensity_inputI C hρ l)

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for the phase code under the Steane tower, on arbitrary encoded inputs**
(Gottesman, Section 15.7.2, Theorems 14.6 and 14.7, Born rule). Let `C` be a CSS circuit with `T`
locations, run on an input density matrix `ρ` (for example magic states), and let
`p_Z, p_X ≥ 0` with `p_b = C(51, 2) p_Z² + 51 p_X ≤ p_th = 1 / 327645`. Under every adversarial
local stochastic biased noise (phase faults of rate at most `p_Z`, other Pauli faults of rate at
most `p_X`) on the phase-code simulation of the level `l` of the Steane tower of `C`, run on the
input encoded `l` times in the Steane code and once in the phase code, the Born-rule outcome
distribution is within `T p_th (p_b / p_th) ^ (2 ^ l)` of that of the ideal circuit `C` on `ρ`.
No hypothesis on the levels, and none on where `C` prepares its qubits. -/
theorem phaseInput_statDist_le (C : STower.Circuit Out) (hC : IsCSS C)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (hreg : failBound 51 1 pZ pX ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (ibiased (phaseTowerI C l) (phaseInputI C ρ l)
      (isDensity_phaseInputI C hρ l)) I) (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out (MTower.bornLawI C ρ 0) ≤
      Fintype.card C.L * (towerThreshold * (failBound 51 1 pZ pX / towerThreshold) ^ (2 ^ l)) := by
  set R := phaseReductionI (MTower.towerI C l) (isCSS_towerI C hC l)
    (MTower.isDensity_inputI C hρ l)
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have hrate : ∀ j, (R.reduce ν).rate j ≤ failBound 51 1 pZ pX := fun j => by
    rw [LevelReduction.reduce_rate]
    exact le_trans (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x)
      fun x _ => hν x) (rate_phaseReductionI_le _ _ _ hZ hX j)
  rw [← R.reduce_out ν]
  exact MTower.towerI_statDist_le C hρ hf hreg l (R.reduce ν) hrate

/-- **Theorem 10.4 for the phase code under the Steane tower, on arbitrary encoded inputs**: if
`C(51, 2) p_Z² + 51 p_X < 1 / 327645`, the phase-code simulations of the levels of the tower of
the CSS circuit `C` on the encoded input `ρ` reach every accuracy, under every adversarial local
stochastic biased noise of rates `p_Z` and `p_X`. -/
theorem phaseInput_toleratesRate (C : STower.Circuit Out) (hC : IsCSS C)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (hreg : failBound 51 1 pZ pX < towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (ibiased (phaseTowerI C l) (phaseInputI C ρ l)
        (isDensity_phaseInputI C hρ l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (MTower.bornLawI C ρ 0)
            ≤ ε := by
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  exact toleratesRate_of_bottom (Loc := fun k => (MTower.towerI C k).L) (I := I)
    (fun k => MTower.inoisy (MTower.towerI C k) (MTower.inputI C ρ k)
      (MTower.isDensity_inputI C hρ k))
    (fun k => ibiased (phaseTowerI C k) (phaseInputI C ρ k) (isDensity_phaseInputI C hρ k))
    (fun k => phaseReductionI (MTower.towerI C k) (isCSS_towerI C hC k)
      (MTower.isDensity_inputI C hρ k))
    (fun _ => biasedRate pZ pX) (fun k j => rate_phaseReductionI_le _ _ _ hZ hX j)
    (MTower.towerI_toleratesRate C hρ hf hreg)

end Tower

/-! ### Example: a magic state measured under biased noise above the Steane threshold -/

section Example

open PhaseCodeThreshold

/-- **The `T` injection without feed-forward, a CSS circuit**: prepare `|+⟩` on the qubit `0`
(location `0`), `CNOT` from `0` to the magic qubit `1` (location `1`), measure `1` in the `Z`
basis (location `2`), wait twice on `0` (locations `3`, `4`) and measure `0` in the `X` basis
(location `5`). On the magic state `|A⟩ = T |+⟩` of the qubit `1` it leaves `T |+⟩` or
`X T† |+⟩` on the qubit `0`, which give the same `X` statistics. -/
abbrev tCSS : STower.Circuit Bool where
  Q := Fin 2
  L := Fin 6
  prog := [(0, .prep 0), (1, .cnot 0 1 (by decide)), (2, .meas 1), (3, .wait 0), (4, .wait 0),
    (5, .meas 0)]
  nodup := by decide
  complete := by decide
  basis l := l == 0 || l == 5
  readout r := r 5
  had _ := false
  ph _ := false
  dg _ := false

theorem isCSS_tCSS : IsCSS tCSS := fun _ => ⟨rfl, rfl⟩

theorem tCSS_heis (a : Fin 6 → Bool) : tCSS.heis 0 a = MTower.tHeis true (a 2) (a 5) := by
  simp only [STower.Circuit.heis, STower.sback, List.foldr, Pi.zero_apply]
  generalize a 5 = c5
  generalize a 4 = c4
  generalize a 3 = c3
  generalize a 2 = c2
  generalize a 1 = c1
  generalize a 0 = c0
  revert c0 c1 c2 c3 c4 c5
  decide +kernel

theorem fhat_tCSS (a2 a5 : Bool) :
    fhat (MTower.recDistI tCSS MTower.rhoA 0) (MTower.ch a2 a5) =
      if a2 then 0 else if a5 then (Real.sqrt 2)⁻¹ else 1 := by
  rw [MTower.fourier_recDistI, tCSS_heis, MTower.re_trace_rhoA]
  cases a2 <;> cases a5 <;> rfl

/-- **The ideal outcome distribution of `tCSS` on the magic state**: the outcome is `0` with
probability `(2 + √2) / 4 = cos² (π / 8)`. -/
theorem bornLawI_tCSS : MTower.bornLawI tCSS MTower.rhoA 0 = fun x =>
    if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := by
  funext x
  rw [MTower.bornLawI_eq]
  have e : ∀ r : Fin 6 → Bool, (if tCSS.readout r = x then
      MTower.recDistI tCSS MTower.rhoA 0 r else 0) =
      ∑ b, if r 2 = b ∧ r 5 = x then MTower.recDistI tCSS MTower.rhoA 0 r else 0 := by
    intro r
    change (if r 5 = x then _ else 0) = _
    rw [Fintype.sum_bool]
    generalize r 2 = u
    cases u <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Fintype.sum_bool, MTower.sum_ind,
    MTower.sum_ind]
  rw [fhat_tCSS, fhat_tCSS, fhat_tCSS, fhat_tCSS]
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  cases x <;> norm_num [MTower.sgnB, hs] <;> ring

/-- **A magic state measured through the phase code and the Steane tower, under biased noise
above the Steane threshold.** With phase rate `p_Z = 10⁻⁵ > p_th = 1 / 327645` and no other
fault, the Born-rule outcome distribution of every level `l` of the phase-code simulation of the
Steane tower of `tCSS`, run on `|0⟩ ⊗ |A⟩` encoded `l` times in the Steane code and once in the
phase code, is within `6 p_th (p_b / p_th) ^ (2 ^ l)` of `((2 + √2) / 4, (2 - √2) / 4)`, with
`p_b = C(51, 2) 10⁻¹⁰ < p_th`. -/
theorem tCSS_phaseCode_statDist_le {I : Type} [Fintype I] (l : ℕ)
    (ν : AdvNoise (ibiased (phaseTowerI tCSS l) (phaseInputI tCSS MTower.rhoA l)
      (isDensity_phaseInputI tCSS MTower.isDensity_rhoA l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate (1 / 100000) 0 x) :
    totalVariationDistance ν.out (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) /
        4) ≤
      6 * (towerThreshold * (failBound 51 1 (1 / 100000) 0 / towerThreshold) ^ (2 ^ l)) := by
  have h := phaseInput_statDist_le tCSS isCSS_tCSS MTower.isDensity_rhoA (by norm_num) le_rfl
    PhaseTower.exists_rate_above_steane.2.le l ν hν
  rwa [bornLawI_tCSS, show Fintype.card tCSS.L = 6 from rfl, Nat.cast_ofNat] at h

end Example

end PhaseInput
