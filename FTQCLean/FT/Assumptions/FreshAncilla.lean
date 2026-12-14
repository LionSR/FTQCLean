/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Noise

/-!
# Measurement-free error correction and fresh ancillas

Gottesman's Sections 15.3 and 15.4 examine two more assumptions of the basic model: that qubits
can be measured during the computation, and that fresh qubits can be prepared during the
computation.

**No intermediate measurement (Section 15.3).** The syndrome measurement and the classically
controlled correction of an error-correction gadget can be replaced by a quantum circuit: compute
the syndrome into an ancilla, apply the correction controlled by the ancilla, discard the
ancilla. With a fresh ancilla this has exactly the channel of measuring and correcting
(`CoherentCorrection.map_coherentEC_zero`); with an ancilla that still holds a value `a`, the
correction is that of the syndrome shifted by `a` (`CoherentCorrection.map_coherentEC`). For
bit-flip codes (the repetition code, and the bit-flip part of the Steane code with the per-qubit
decoders `g_j` of Figure 15.5) the coherent correction undoes every single bit flip on every code
state, and a stale ancilla flips a qubit of the error-free state of the repetition code. The
classical side is a repetition code: wrong control bits cost one qubit each, the majority is
right when fewer than half of the copies are wrong, recomputing the majority is safe and
duplicating a bit is not. A magic state encoded level by level has a bounded total error
(Section 15.3.2).

**No fresh ancillas (Section 15.4).** Theorem 15.4: in a closed system of `n` qubits in which every
time step is an arbitrary unitary followed by the depolarizing channel of eq. (1.20) on every
qubit, the state approaches the maximally mixed state exponentially fast. The proof here works
with the Hilbert-Schmidt norm instead of the entropy: the depolarizing channel on qubit `i` is
`(1 - q) id + q Π_i` with `q = 4 p / 3` and `Π_i` the twirl of qubit `i`, an orthogonal projection
for the Hilbert-Schmidt inner product; the twirls commute, all of them together map a traceless
matrix to zero, and so `‖ρ_t - I / 2 ^ n‖ ≤ (1 - 4p/3) ^ t ‖ρ_0 - I / 2 ^ n‖`. The purity
`Tr ρ_t²` therefore tends to its minimum `1 / 2 ^ n`, and every outcome probability of a final
measurement to `1 / 2 ^ n`. More generally, random-unitary (unital) noise never increases the
purity, so no cold ancilla can be produced; non-unital noise can: amplitude damping relaxes every
qubit to `|0⟩` and complete damping is a reset (Section 15.4.3). The dephasing channel keeps
classical states, so ancillas prepared in `|0⟩` at the start stay fresh.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2024),
Sections 15.3.1, 15.3.2 (Figures 15.4, 15.5), 15.4.1-15.4.3 (Theorem 15.4, eqs. (15.5)-(15.11));
Definitions 1.2-1.5 and eq. (1.20) for the channels.

## Main definitions

* `CoherentCorrection.measuredEC`, `CoherentCorrection.coherentEC`: measured and coherent
  correction, as Kraus families.
* `CoherentCorrection.flipMat`, `CoherentCorrection.bitFlipEC`, `CoherentCorrection.columnDecoder`,
  `CoherentCorrection.repetitionChecks`, `CoherentCorrection.hammingChecks`.
* `CoherentCorrection.IsMajority`.
* `FreshAncilla.hsNormSq`: the squared Hilbert-Schmidt norm.
* `FreshAncilla.twirl`, `FreshAncilla.depolSite`, `FreshAncilla.depolList`,
  `FreshAncilla.siteKraus`, `FreshAncilla.depolarizeAll`, `FreshAncilla.maxMixed`,
  `FreshAncilla.evolve`.

## Main statements

* `CoherentCorrection.map_coherentEC`, `CoherentCorrection.map_coherentEC_zero`,
  `CoherentCorrection.isTP_measuredEC`: deferred measurement.
* `CoherentCorrection.bitFlipEC_corrects`, `CoherentCorrection.bitFlipEC_corrects_single`,
  `CoherentCorrection.bitFlipEC_stale`, `CoherentCorrection.repetition_stale_ancilla`.
* `CoherentCorrection.flipMat_eq_flipMat_wrong_mul`,
  `CoherentCorrection.isMajority_of_two_mul_card_ne_lt`, `CoherentCorrection.IsMajority.eq`,
  `CoherentCorrection.card_wrong_le_of_recompute`, `CoherentCorrection.card_wrong_of_duplicate`.
* `CoherentCorrection.accumulated_error_le`: Section 15.3.2.
* `FreshAncilla.hsNormSq_eq_twirl_add`: the twirl is an orthogonal projection.
* `FreshAncilla.hsNormSq_depolList_le_of_twirlList_eq_zero`: the contraction lemma.
* `FreshAncilla.map_siteKraus_depolarizingChannel`: eq. (1.20) on one qubit of a register.
* `FreshAncilla.closedSystem_depolarizing`, `FreshAncilla.purity_evolve_le`,
  `FreshAncilla.normSq_diag_evolve_sub_le`, `FreshAncilla.tendsto_hsNormSq_evolve`: Theorem 15.4.
* `FreshAncilla.hsNormSq_map_mixture_le`, `FreshAncilla.hsNormSq_unital_evolve_le`: unital noise
  cannot purify.
* `FreshAncilla.map_dephasingChannel_of_diagonal`, `FreshAncilla.amplitudeDamping_iterate`,
  `FreshAncilla.tendsto_amplitudeDamping_excited`, `FreshAncilla.amplitudeDamping_one_reset`,
  `FreshAncilla.map_amplitudeDampingChannel_one_ne`: Section 15.4.3.

## Not formalized

The entropy form of Theorem 15.4 (eqs. (15.5)-(15.11), which need conditional entropies), the
fault-tolerance analysis of the classical repetition-code circuits, the slow-measurement
protocol with Pauli frames and magic-state injection of Section 15.3.2 beyond the convergence of
the encoding error, algorithmic cooling, and the threshold for general non-unital noise.
-/

open Matrix Finset

namespace CoherentCorrection

section General
variable {α σ : Type} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ] [AddCommGroup σ]
def synProj (syn : α → σ) (s : σ) : Matrix α α ℂ :=
  Matrix.diagonal fun x => if syn x = s then 1 else 0

def measuredEC (syn : α → σ) (V : σ → Matrix α α ℂ) : KrausFamily α α :=
  ⟨σ, fun s => V s * synProj syn s⟩

def extract (syn : α → σ) : Matrix (α × σ) (α × σ) ℂ :=
  Matrix.of fun p' p => if p'.1 = p.1 ∧ p'.2 = p.2 + syn p.1 then 1 else 0

def controlled (V : σ → Matrix α α ℂ) : Matrix (α × σ) (α × σ) ℂ :=
  Matrix.of fun p' p => if p'.2 = p.2 then V p.2 p'.1 p.1 else 0

def attachAncilla (a : σ) : Matrix (α × σ) α ℂ :=
  Matrix.of fun p x => if p.1 = x ∧ p.2 = a then 1 else 0

def traceOutAncilla : KrausFamily (α × σ) α :=
  ⟨σ, fun b => Matrix.of fun x p => if p.1 = x ∧ p.2 = b then 1 else 0⟩

def coherentEC (syn : α → σ) (V : σ → Matrix α α ℂ) (a : σ) : KrausFamily α α :=
  (traceOutAncilla (α := α) (σ := σ)).comp
    (KrausFamily.single (controlled V * extract syn * attachAncilla a))

theorem extract_mul_attachAncilla (syn : α → σ) (a : σ) :
    extract syn * attachAncilla (α := α) a =
      Matrix.of fun (p : α × σ) (x : α) => if p.1 = x ∧ p.2 = a + syn x then 1 else 0 := by
  ext p x
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x, a)]
  · simp [extract, attachAncilla]
  · intro q hq
    have : ¬(q.1 = x ∧ q.2 = a) := fun h => hq (Prod.ext h.1 h.2)
    simp [attachAncilla, this]

theorem controlled_mul_extract_mul_attachAncilla (syn : α → σ) (V : σ → Matrix α α ℂ) (a : σ) :
    controlled V * extract syn * attachAncilla (α := α) a =
      Matrix.of fun (p : α × σ) (x : α) => if p.2 = a + syn x then V p.2 p.1 x else 0 := by
  ext p x
  rw [Matrix.mul_assoc, extract_mul_attachAncilla, Matrix.mul_apply,
    Fintype.sum_eq_single (x, a + syn x)]
  · simp only [controlled, of_apply, and_self, ↓reduceIte, mul_one]
    split_ifs with h
    · rw [h]
    · rfl
  · intro q hq
    have : ¬(q.1 = x ∧ q.2 = a + syn x) := fun h => hq (Prod.ext h.1 h.2)
    simp [this]

theorem coherentEC_op (syn : α → σ) (V : σ → Matrix α α ℂ) (a : σ) (b : σ) :
    (coherentEC syn V a).op ((b, ()) : σ × Unit) = V b * synProj syn (b - a) := by
  change (traceOutAncilla (α := α)).op b * (controlled V * extract syn * attachAncilla a) =
    V b * synProj syn (b - a)
  rw [controlled_mul_extract_mul_attachAncilla]
  ext x' x
  rw [synProj, mul_diagonal, Matrix.mul_apply, Fintype.sum_eq_single (x', b)]
  · simp only [traceOutAncilla, of_apply, and_self, ↓reduceIte, one_mul, eq_sub_iff_add_eq]
    by_cases h : b = a + syn x
    · simp [h, add_comm]
    · have h' : ¬syn x + a = b := fun e => h (by rw [← e, add_comm])
      simp [h, h']
  · intro q hq
    have : ¬(q.1 = x' ∧ q.2 = b) := fun h => hq (Prod.ext h.1 h.2)
    simp [traceOutAncilla, this]

/-- **Deferred measurement** (Gottesman, Section 15.3.1): coherent error correction with an
ancilla prepared in `|a⟩` has the same channel as measuring the syndrome and applying the
correction `V (s + a)` for the outcome `s`. -/
theorem map_coherentEC (syn : α → σ) (V : σ → Matrix α α ℂ) (a : σ) (ρ : Matrix α α ℂ) :
    (coherentEC syn V a).map ρ = (measuredEC syn fun s => V (s + a)).map ρ := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  change ∑ q : σ × Unit, (coherentEC syn V a).op q * ρ * ((coherentEC syn V a).op q)ᴴ =
    ∑ s : σ, (V (s + a) * synProj syn s) * ρ * (V (s + a) * synProj syn s)ᴴ
  rw [Fintype.sum_prod_type]
  simp only [Fintype.univ_unit, sum_singleton, coherentEC_op]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun b => by
    simp only [Equiv.subRight_apply, sub_add_cancel]

/-- **Coherent correction equals measured correction** when the ancilla is fresh (`|0⟩`): the
circuit "compute the syndrome into a fresh ancilla, apply the correction controlled by the
ancilla, discard the ancilla" has exactly the channel of "measure the syndrome, apply the
correction for the outcome" (Gottesman, Section 15.3.1). -/
theorem map_coherentEC_zero (syn : α → σ) (V : σ → Matrix α α ℂ) (ρ : Matrix α α ℂ) :
    (coherentEC syn V 0).map ρ = (measuredEC syn V).map ρ := by
  rw [map_coherentEC]
  simp only [add_zero]

omit [Fintype α] [Fintype σ] [AddCommGroup σ] in
theorem synProj_conjTranspose (syn : α → σ) (s : σ) : (synProj syn s)ᴴ = synProj syn s := by
  rw [synProj, diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : syn x = s <;> simp [h]

omit [Fintype σ] [AddCommGroup σ] in
theorem synProj_mul_self (syn : α → σ) (s : σ) : synProj syn s * synProj syn s = synProj syn s := by
  rw [synProj, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

omit [AddCommGroup σ] in
/-- The measured correction with unitary corrections is a quantum channel. -/
theorem isTP_measuredEC (syn : α → σ) {V : σ → Matrix α α ℂ} (hV : ∀ s, (V s)ᴴ * V s = 1) :
    (measuredEC syn V).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  change ∑ s : σ, (V s * synProj syn s)ᴴ * (V s * synProj syn s) = 1
  simp_rw [conjTranspose_mul, synProj_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (V _)ᴴ, hV, Matrix.one_mul, synProj_mul_self]
  ext x y
  simp only [synProj, Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    rw [Fintype.sum_eq_single (syn x)]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  · simp

end General

/-! ### Bit-flip codes: the repetition code and the bit-flip part of the Steane code -/

section BitFlip

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> decide

omit [Fintype ι] [DecidableEq ι] in
theorem vec_add_self (e : ι → ZMod 2) : e + e = 0 := funext fun j => zmod2_add_self (e j)

/-- The bit-flip operator `X^e`: it adds `e` to every basis state. -/
def flipMat (e : ι → ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x' x => if x' = x + e then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem flipMat_eq_iff (e x' x : ι → ZMod 2) : x' = x + e ↔ x = x' + e := by
  constructor <;> rintro rfl <;> rw [add_assoc, vec_add_self, add_zero]

theorem flipMat_mul_apply (e : ι → ZMod 2) (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (x' x : ι → ZMod 2) : (flipMat e * M) x' x = M (x' + e) x := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x' + e)]
  · simp [flipMat, flipMat_eq_iff]
  · intro u hu
    simp [flipMat, flipMat_eq_iff, hu]

theorem mul_flipMat_apply (e : ι → ZMod 2) (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (x' x : ι → ZMod 2) : (M * flipMat e) x' x = M x' (x + e) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x + e)]
  · simp [flipMat]
  · intro u hu
    simp [flipMat, hu]

theorem flipMat_mul_flipMat (e f : ι → ZMod 2) : flipMat e * flipMat f = flipMat (e + f) := by
  ext x' x
  rw [flipMat_mul_apply]
  simp only [flipMat, of_apply]
  congr 1
  apply propext
  rw [flipMat_eq_iff, flipMat_eq_iff (e + f)]
  constructor <;> intro h <;> rw [h] <;> abel_nf

omit [DecidableEq ι] in
theorem flipMat_zero : flipMat (0 : ι → ZMod 2) = 1 := by
  ext x' x
  simp [flipMat, Matrix.one_apply]

theorem flipMat_mul_self (e : ι → ZMod 2) : flipMat e * flipMat e = 1 := by
  rw [flipMat_mul_flipMat, vec_add_self, flipMat_zero]

omit [DecidableEq ι] in
theorem conjTranspose_flipMat (e : ι → ZMod 2) : (flipMat e)ᴴ = flipMat e := by
  ext x' x
  simp only [conjTranspose_apply, flipMat, of_apply]
  by_cases h : x' = x + e
  · have h' : x = x' + e := (flipMat_eq_iff e x' x).mp h
    simp only [eq_true h, eq_true h', ↓reduceIte, star_one]
  · have h' : ¬x = x' + e := fun h' => h ((flipMat_eq_iff e x' x).mpr h')
    simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]

/-- The syndrome map of the parity-check matrix `H`. -/
def parity (H : Matrix κ ι (ZMod 2)) (x : ι → ZMod 2) : κ → ZMod 2 := H *ᵥ x

/-- A state of the code: its density matrix is supported on the codewords `H x = 0`. -/
def IsCodeState (H : Matrix κ ι (ZMod 2)) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  ∀ x y, ρ x y ≠ 0 → H *ᵥ x = 0 ∧ H *ᵥ y = 0

omit [DecidableEq κ] in
/-- After a bit-flip error `X^e` on a code state, only the syndrome `H e` occurs. -/
theorem synProj_flip_conj (H : Matrix κ ι (ZMod 2)) {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hρ : IsCodeState H ρ) (e : ι → ZMod 2) (s : κ → ZMod 2) :
    synProj (parity H) s * (flipMat e * ρ * flipMat e) * synProj (parity H) s =
      if s = H *ᵥ e then flipMat e * ρ * flipMat e else 0 := by
  have hentry : ∀ x' x, (flipMat e * ρ * flipMat e) x' x = ρ (x' + e) (x + e) := by
    intro x' x; rw [mul_flipMat_apply, flipMat_mul_apply]
  have hsyn : ∀ x, H *ᵥ (x + e) = 0 ↔ H *ᵥ x = H *ᵥ e := by
    intro x
    rw [mulVec_add]
    constructor
    · intro h
      have := congrArg (· + H *ᵥ e) h
      simpa [add_assoc, vec_add_self] using this
    · intro h; rw [h, vec_add_self]
  ext x' x
  rw [synProj, mul_diagonal, diagonal_mul, hentry]
  by_cases h0 : ρ (x' + e) (x + e) = 0
  · split_ifs <;> simp [h0, hentry]
  obtain ⟨hx', hx⟩ := hρ _ _ h0
  have e1 : parity H x' = H *ᵥ e := (hsyn x').mp hx'
  have e2 : parity H x = H *ᵥ e := (hsyn x).mp hx
  by_cases hs : s = H *ᵥ e
  · simp [hs, e1, e2, hentry]
  · simp [hs, e1, Ne.symm hs]

/-- The coherent bit-flip correction with decoder `dec`, ancilla prepared in `|a⟩`: the parity
checks of `H` are computed into the ancilla by CNOT gates, and the bit flips `X^(dec s)` are
applied controlled by the ancilla value `s` (Toffoli-type gates), then the ancilla is
discarded. -/
noncomputable def bitFlipEC (H : Matrix κ ι (ZMod 2)) (dec : (κ → ZMod 2) → (ι → ZMod 2))
    (a : κ → ZMod 2) : KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  coherentEC (parity H) (fun s => flipMat (dec s)) a

/-- The channel of the coherent bit-flip correction on `X^e ρ X^e` for a code state `ρ`: the
correction `X^(dec (H e + a))` is applied. -/
theorem map_bitFlipEC_flip (H : Matrix κ ι (ZMod 2)) (dec : (κ → ZMod 2) → (ι → ZMod 2))
    (a : κ → ZMod 2) {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsCodeState H ρ)
    (e : ι → ZMod 2) :
    (bitFlipEC H dec a).map (flipMat e * ρ * (flipMat e)ᴴ) =
      flipMat (dec (H *ᵥ e + a)) * (flipMat e * ρ * flipMat e) * flipMat (dec (H *ᵥ e + a)) := by
  rw [bitFlipEC, map_coherentEC, KrausFamily.map_apply, conjTranspose_flipMat]
  change ∑ s, (flipMat (dec (s + a)) * synProj (parity H) s) * (flipMat e * ρ * flipMat e) *
    (flipMat (dec (s + a)) * synProj (parity H) s)ᴴ = _
  have hterm : ∀ s, (flipMat (dec (s + a)) * synProj (parity H) s) * (flipMat e * ρ * flipMat e) *
      (flipMat (dec (s + a)) * synProj (parity H) s)ᴴ =
      if s = H *ᵥ e then flipMat (dec (s + a)) * (flipMat e * ρ * flipMat e) *
        flipMat (dec (s + a)) else 0 := by
    intro s
    rw [conjTranspose_mul, synProj_conjTranspose, conjTranspose_flipMat]
    have := synProj_flip_conj H hρ e s
    calc flipMat (dec (s + a)) * synProj (parity H) s * (flipMat e * ρ * flipMat e) *
          (synProj (parity H) s * flipMat (dec (s + a)))
        = flipMat (dec (s + a)) * (synProj (parity H) s * (flipMat e * ρ * flipMat e) *
          synProj (parity H) s) * flipMat (dec (s + a)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [this]; split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_ite_eq']
  simp

/-- **Coherent correction of bit flips** (Gottesman, Section 15.3.1 and Figure 15.5): with a
fresh ancilla, the measurement-free correction with a decoder that is right on the syndrome of
the error `e` returns every code state exactly: `X^e ρ X^e ↦ ρ`. -/
theorem bitFlipEC_corrects (H : Matrix κ ι (ZMod 2)) (dec : (κ → ZMod 2) → (ι → ZMod 2))
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsCodeState H ρ) {e : ι → ZMod 2}
    (he : dec (H *ᵥ e) = e) :
    (bitFlipEC H dec 0).map (flipMat e * ρ * (flipMat e)ᴴ) = ρ := by
  rw [map_bitFlipEC_flip H dec 0 hρ e, add_zero, he]
  simp only [← Matrix.mul_assoc, flipMat_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, flipMat_mul_self, Matrix.mul_one]

/-- **Stale ancillas corrupt the data** (Gottesman, Sections 15.3.1 and 15.4): if the ancilla is
not fresh but still holds the value `a`, as an ancilla reused without reset does, the coherent
correction applies `X^(dec a)` to an error-free code state. -/
theorem bitFlipEC_stale (H : Matrix κ ι (ZMod 2)) (dec : (κ → ZMod 2) → (ι → ZMod 2))
    (a : κ → ZMod 2) {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsCodeState H ρ) :
    (bitFlipEC H dec a).map ρ = flipMat (dec a) * ρ * flipMat (dec a) := by
  have h := map_bitFlipEC_flip H dec a hρ 0
  simp only [flipMat_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, mulVec_zero,
    zero_add] at h
  exact h

/-! ### The column decoder: correcting every single bit flip -/

/-- The decoder of Figure 15.5: the bit `j` is flipped when the syndrome is the column `j` of the
parity-check matrix (the function `g_j` of the figure). -/
def columnDecoder (H : Matrix κ ι (ZMod 2)) (s : κ → ZMod 2) : ι → ZMod 2 :=
  fun j => if (fun i => H i j) = s then 1 else 0

/-- A parity-check matrix with nonzero, pairwise distinct columns: the condition for its code to
correct every single bit flip. -/
def ColumnsDistinct (H : Matrix κ ι (ZMod 2)) : Prop :=
  (∀ j, (fun i => H i j) ≠ 0) ∧ ∀ j k, (fun i => H i j) = (fun i => H i k) → j = k

omit [DecidableEq ι] [DecidableEq κ] in
theorem columnDecoder_zero {H : Matrix κ ι (ZMod 2)} (hH : ColumnsDistinct H) :
    columnDecoder H (H *ᵥ 0) = 0 := by
  funext j
  simp [columnDecoder, hH.1 j]

omit [DecidableEq κ] in
theorem columnDecoder_single {H : Matrix κ ι (ZMod 2)} (hH : ColumnsDistinct H) (j : ι) :
    columnDecoder H (H *ᵥ Pi.single j 1) = Pi.single j 1 := by
  have hcol : H *ᵥ Pi.single j 1 = fun i => H i j := by
    funext i; simp [mulVec, dotProduct, Pi.single_apply]
  funext k
  rw [hcol, columnDecoder]
  by_cases hk : k = j
  · subst hk; simp
  · have : (fun i => H i k) ≠ (fun i => H i j) := fun h => hk (hH.2 k j h)
    simp [this, hk]

/-- **Coherent correction of every single bit flip**: for a parity-check matrix with distinct
nonzero columns, the measurement-free correction with the column decoder and a fresh ancilla
corrects every bit flip on at most one qubit of every code state. -/
theorem bitFlipEC_corrects_single {H : Matrix κ ι (ZMod 2)} (hH : ColumnsDistinct H)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsCodeState H ρ) (j : ι) :
    (bitFlipEC H (columnDecoder H) 0).map
        (flipMat (Pi.single j 1) * ρ * (flipMat (Pi.single j 1))ᴴ) = ρ ∧
      (bitFlipEC H (columnDecoder H) 0).map ρ = ρ := by
  refine ⟨bitFlipEC_corrects H _ hρ (columnDecoder_single hH j), ?_⟩
  have := bitFlipEC_corrects H _ hρ (columnDecoder_zero hH)
  simpa [flipMat_zero] using this

end BitFlip

/-! ### The repetition code and the Steane code -/

section Examples

/-- The parity checks `Z₁Z₂`, `Z₂Z₃` of the three-qubit repetition code. -/
def repetitionChecks : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1]

theorem repetitionChecks_columnsDistinct : ColumnsDistinct repetitionChecks := by
  unfold ColumnsDistinct repetitionChecks
  decide

/-- The parity checks of the classical Hamming code: the column `j` is the binary expansion of
`j + 1`. They are the `X`-type and the `Z`-type checks of the seven-qubit Steane code. -/
def hammingChecks : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1; 0, 1, 1, 0, 0, 1, 1; 0, 0, 0, 1, 1, 1, 1]

theorem hammingChecks_columnsDistinct : ColumnsDistinct hammingChecks := by
  unfold ColumnsDistinct hammingChecks
  decide

/-- The state `|000⟩` of the repetition code is a code state. -/
theorem isCodeState_single_zero {ι κ : Type} [Fintype ι]
    (H : Matrix κ ι (ZMod 2)) : IsCodeState H (Matrix.single (0 : ι → ZMod 2) 0 (1 : ℂ)) := by
  intro x y h
  simp only [Matrix.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at h
  obtain ⟨rfl, rfl⟩ := h
  simp

/-- **A reused ancilla ruins the repetition code** (Gottesman, Sections 15.3.1 and 15.4): if the
ancilla of the coherent correction of the repetition code still holds a nonzero syndrome `a`
from a previous round, the correction flips a qubit of the error-free state `|000⟩`. -/
theorem repetition_stale_ancilla {a : Fin 2 → ZMod 2} (ha : a ≠ 0) :
    (bitFlipEC repetitionChecks (columnDecoder repetitionChecks) a).map
      (Matrix.single (0 : Fin 3 → ZMod 2) 0 1) ≠ Matrix.single 0 0 1 := by
  have hdec : columnDecoder repetitionChecks a ≠ 0 := by
    revert a
    unfold columnDecoder repetitionChecks
    decide
  rw [bitFlipEC_stale _ _ _ (isCodeState_single_zero _)]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [mul_flipMat_apply, flipMat_mul_apply] at h00
  simp only [zero_add, Matrix.single_apply, and_self] at h00
  split_ifs at h00 with h0
  · exact hdec h0.symm
  · simp at h00

end Examples

/-! ### Classical repetition codes controlling quantum gates -/

section Control

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Wrong control bits cost one qubit each** (Gottesman, Section 15.3.1): when each qubit of a
block is corrected by `X` controlled by its own classical bit, the applied correction `X^c`
differs from the intended `X^c₀` by bit flips exactly on the qubits whose control bit is wrong:
`X^c = X^(c - c₀) X^c₀`, and `c - c₀` is supported on `{j | c j ≠ c₀ j}`. -/
theorem flipMat_eq_flipMat_wrong_mul (c c₀ : ι → ZMod 2) :
    flipMat c = flipMat (c - c₀) * flipMat c₀ ∧ ∀ j, (c - c₀) j ≠ 0 ↔ c j ≠ c₀ j := by
  refine ⟨by rw [flipMat_mul_flipMat, sub_add_cancel], fun j => ?_⟩
  simp [sub_eq_zero]

/-- The value `b` is a strict majority of the `s` copies `v`. -/
def IsMajority {β : Type*} [DecidableEq β] {s : ℕ} (v : Fin s → β) (b : β) : Prop :=
  s < 2 * #(univ.filter fun k => v k = b)

/-- If fewer than half of the copies are wrong, the right value is the majority. -/
theorem isMajority_of_two_mul_card_ne_lt {β : Type*} [DecidableEq β] {s : ℕ} {v : Fin s → β}
    {b : β} (h : 2 * #(univ.filter fun k => v k ≠ b) < s) : IsMajority v b := by
  unfold IsMajority
  have := card_filter_add_card_filter_not (s := univ) (fun k => v k = b)
  simp only [card_univ, Fintype.card_fin] at this
  have e : #(univ.filter fun k => v k ≠ b) = #(univ.filter fun k => ¬v k = b) := rfl
  omega

/-- The majority is unique. -/
theorem IsMajority.eq {β : Type*} [DecidableEq β] {s : ℕ} {v : Fin s → β} {b b' : β}
    (hb : IsMajority v b) (hb' : IsMajority v b') : b = b' := by
  by_contra hne
  have hdisj : Disjoint (univ.filter fun k => v k = b) (univ.filter fun k => v k = b') := by
    rw [disjoint_filter]
    intro k _ h1 h2
    exact hne (h1.symm.trans h2)
  have := card_union_of_disjoint hdisj
  have hle : #((univ.filter fun k => v k = b) ∪ (univ.filter fun k => v k = b')) ≤ s := by
    simpa using card_le_univ ((univ.filter fun k => v k = b) ∪ (univ.filter fun k => v k = b'))
  unfold IsMajority at hb hb'
  omega

/-- **Recomputing the majority** (Gottesman, Section 15.3.1): if each of `s` new copies is
computed separately from the old ones and the copies whose computation had no fault are right,
the number of wrong new copies is at most the number of faulty computations. -/
theorem card_wrong_le_of_recompute {β : Type*} [DecidableEq β] {s : ℕ} {w : Fin s → β} {b : β}
    (K : Finset (Fin s)) (hw : ∀ k ∉ K, w k = b) :
    #(univ.filter fun k => w k ≠ b) ≤ #K :=
  card_le_card fun k hk => by
    by_contra hkK
    exact (mem_filter.mp hk).2 (hw k hkK)

/-- **Duplicating a bit is unsafe** (Gottesman, Section 15.3.1): copying one wrong bit of a
repetition code to make `s` new copies makes all of them wrong. -/
theorem card_wrong_of_duplicate {β : Type*} [DecidableEq β] {n s : ℕ} (v : Fin n → β) (j : Fin n)
    {b : β} (hj : v j ≠ b) : #(univ.filter fun _k : Fin s => v j ≠ b) = s := by
  simp [hj]

end Control

/-! ### Delayed measurement: encoding a magic state level by level (Section 15.3.2) -/

/-- **The accumulated error of a level-by-level encoding converges** (Gottesman,
Section 15.3.2): if encoding a magic state one more level (followed by error correction) adds a
logical error of at most `c * β ^ k` at level `k`, with `β < 1`, then the total logical error of
the level-`l` magic state is at most `ε₀ + c / (1 - β)` for every `l`, a constant independent of
the number of levels. -/
theorem accumulated_error_le {ε : ℕ → ℝ} {ε₀ c β : ℝ} (hc : 0 ≤ c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h0 : ε 0 ≤ ε₀) (hstep : ∀ k, ε (k + 1) ≤ ε k + c * β ^ k) (l : ℕ) :
    ε l ≤ ε₀ + c / (1 - β) := by
  have hsum : ∀ l, ε l ≤ ε₀ + c * ∑ k ∈ range l, β ^ k := by
    intro l
    induction l with
    | zero => simpa using h0
    | succ l ih =>
      rw [sum_range_succ, mul_add]
      linarith [hstep l]
  refine (hsum l).trans ?_
  have hgeom : ∑ k ∈ range l, β ^ k ≤ 1 / (1 - β) := by
    rw [geom_sum_eq hβ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hβ0 l]) (by linarith)
  calc ε₀ + c * ∑ k ∈ range l, β ^ k ≤ ε₀ + c * (1 / (1 - β)) := by gcongr
    _ = ε₀ + c / (1 - β) := by ring

end CoherentCorrection


namespace FreshAncilla

/-! ## The Hilbert-Schmidt norm -/

section HS

variable {α : Type} [Fintype α]

/-- The squared Hilbert-Schmidt norm `Tr (Aᴴ A) = ∑ |A x y| ^ 2` of a matrix. For a density
matrix it is the purity `Tr ρ ^ 2`. -/
noncomputable def hsNormSq (A : Matrix α α ℂ) : ℝ := ∑ x, ∑ y, Complex.normSq (A x y)

theorem hsNormSq_nonneg (A : Matrix α α ℂ) : 0 ≤ hsNormSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem hsNormSq_smul (c : ℝ) (A : Matrix α α ℂ) :
    hsNormSq ((c : ℂ) • A) = c ^ 2 * hsNormSq A := by
  simp only [hsNormSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, mul_sum]
  ring_nf

theorem hsNormSq_zero : hsNormSq (0 : Matrix α α ℂ) = 0 := by simp [hsNormSq]

theorem entry_normSq_le_hsNormSq (A : Matrix α α ℂ) (x y : α) :
    Complex.normSq (A x y) ≤ hsNormSq A :=
  calc Complex.normSq (A x y) ≤ ∑ y', Complex.normSq (A x y') :=
        single_le_sum (f := fun y' => Complex.normSq (A x y'))
          (fun _ _ => Complex.normSq_nonneg _) (mem_univ y)
    _ ≤ hsNormSq A :=
        single_le_sum (f := fun x' => ∑ y', Complex.normSq (A x' y'))
          (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ x)

/-- The squared Hilbert-Schmidt norm is the trace of `Aᴴ A`. -/
theorem ofReal_hsNormSq (A : Matrix α α ℂ) : (hsNormSq A : ℂ) = (Aᴴ * A).trace := by
  simp only [hsNormSq, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, trace, diag_apply,
    Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]
  exact sum_comm

/-- Conjugation by a unitary preserves the Hilbert-Schmidt norm. -/
theorem hsNormSq_unitary_conj [DecidableEq α] {U : Matrix α α ℂ} (hU : Uᴴ * U = 1)
    (A : Matrix α α ℂ) : hsNormSq (U * A * Uᴴ) = hsNormSq A := by
  apply Complex.ofReal_injective
  rw [ofReal_hsNormSq, ofReal_hsNormSq]
  have : (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * (Aᴴ * A) * Uᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The trace is preserved by unitary conjugation. -/
theorem trace_unitary_conj [DecidableEq α] {U : Matrix α α ℂ} (hU : Uᴴ * U = 1)
    (A : Matrix α α ℂ) : (U * A * Uᴴ).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The squared Hilbert-Schmidt norm is convex: the norm of a mixture is at most the mixture
of the norms. -/
theorem hsNormSq_sum_le {κ : Type} [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) (Y : κ → Matrix α α ℂ) :
    hsNormSq (∑ k, (w k : ℂ) • Y k) ≤ ∑ k, w k * hsNormSq (Y k) := by
  have hconv : ConvexOn ℝ Set.univ (fun z : ℂ => ‖z‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have hentry : ∀ x y, Complex.normSq ((∑ k, (w k : ℂ) • Y k) x y) ≤
      ∑ k, w k * Complex.normSq (Y k x y) := by
    intro x y
    have h := hconv.map_sum_le (t := univ) (w := w) (p := fun k => Y k x y)
      (fun k _ => hw k) hw1 (fun _ _ => Set.mem_univ _)
    simp only [Complex.normSq_eq_norm_sq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    convert h using 2
  calc hsNormSq (∑ k, (w k : ℂ) • Y k) ≤ ∑ x, ∑ y, ∑ k, w k * Complex.normSq (Y k x y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hentry x y
    _ = ∑ x, ∑ k, ∑ y, w k * Complex.normSq (Y k x y) := sum_congr rfl fun x _ => sum_comm
    _ = ∑ k, w k * hsNormSq (Y k) := by rw [sum_comm]; simp only [hsNormSq, mul_sum]

end HS

/-! ## Replacing one qubit by the maximally mixed state -/

section Twirl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A sum over the two values of a bit. -/
theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ c, f c = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- A sum over the two values of a bit, starting from any of them. -/
theorem sum_zmod2_from {M : Type*} [AddCommMonoid M] (a : ZMod 2) (f : ZMod 2 → M) :
    ∑ c, f c = f a + f (a + 1) := by
  rw [sum_zmod2]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rfl
  · rw [add_comm]; rfl

/-- Flipping the bit `i` of a basis state. -/
def flipAt (i : ι) (x : ι → ZMod 2) : ι → ZMod 2 := Function.update x i (x i + 1)

omit [Fintype ι] in
theorem flipAt_flipAt (i : ι) (x : ι → ZMod 2) : flipAt i (flipAt i x) = x := by
  have h : x i + 1 + 1 = x i := by
    rcases F2.eq_zero_or_eq_one (x i) with h | h <;> rw [h] <;> decide
  simp [flipAt, h]

/-- Flipping a bit permutes the basis states. -/
theorem sum_flipAt {M : Type*} [AddCommMonoid M] (i : ι) (G : (ι → ZMod 2) → M) :
    ∑ x, G (flipAt i x) = ∑ x, G x :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (flipAt_flipAt i)) G

omit [Fintype ι] in
theorem update_self_eq (i : ι) (x : ι → ZMod 2) : Function.update x i (x i) = x := by simp

/-- Averaging over the value of one bit. -/
theorem sum_sum_update (i : ι) (G : (ι → ZMod 2) → ℂ) :
    ∑ x, ∑ c, G (Function.update x i c) = 2 * ∑ x, G x := by
  simp_rw [fun x => sum_zmod2_from (x i) fun c => G (Function.update x i c), update_self_eq,
    sum_add_distrib]
  rw [show ∑ x, G (Function.update x i (x i + 1)) = ∑ x, G (flipAt i x) from rfl, sum_flipAt]
  ring

/-- Averaging over the common value of one bit of a pair of basis states. -/
theorem sum_diag_update (i : ι) (K : (ι → ZMod 2) → (ι → ZMod 2) → ℂ) :
    ∑ x, ∑ y, (if x i = y i then ∑ c, K (Function.update x i c) (Function.update y i c) else 0)
      = 2 * ∑ x, ∑ y, if x i = y i then K x y else 0 := by
  have h1 : ∀ x y, (if x i = y i then ∑ c, K (Function.update x i c) (Function.update y i c)
      else 0) = (if x i = y i then K x y else 0) +
        (if (flipAt i x) i = (flipAt i y) i then K (flipAt i x) (flipAt i y) else 0) := by
    intro x y
    by_cases h : x i = y i
    · have h' : (flipAt i x) i = (flipAt i y) i := by simp [flipAt, h]
      have hy : Function.update y i (x i) = y := by rw [h]; exact update_self_eq i y
      simp only [h, h', ↓reduceIte]
      rw [sum_zmod2_from (x i)]
      simp only [flipAt, update_self_eq, hy, ← h]
    · have h' : ¬(flipAt i x) i = (flipAt i y) i := by simpa [flipAt] using h
      simp only [h, h', ↓reduceIte, add_zero]
  have hflip : ∑ x, ∑ y, (if (flipAt i x) i = (flipAt i y) i then K (flipAt i x) (flipAt i y)
      else 0) = ∑ x, ∑ y, if x i = y i then K x y else 0 :=
    (sum_flipAt i fun x => ∑ y, if x i = (flipAt i y) i then K x (flipAt i y) else 0).trans
      (sum_congr rfl fun x _ => sum_flipAt i fun y => if x i = y i then K x y else 0)
  calc _ = ∑ x, ∑ y, ((if x i = y i then K x y else 0) +
        (if (flipAt i x) i = (flipAt i y) i then K (flipAt i x) (flipAt i y) else 0)) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => h1 x y
    _ = _ := by simp only [sum_add_distrib, hflip]; ring

/-- The average of the entries of `ρ` over the common value of the bit `i`. -/
noncomputable def avg (i : ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (x y : ι → ZMod 2) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ c, ρ (Function.update x i c) (Function.update y i c)

omit [Fintype ι] in
theorem avg_update (i : ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (x y : ι → ZMod 2)
    (c : ZMod 2) : avg i ρ (Function.update x i c) (Function.update y i c) = avg i ρ x y := by
  simp only [avg, Function.update_idem]

/-- The *twirl* of the qubit `i`: the operation that replaces qubit `i` by the maximally mixed
state, `ρ ↦ (I / 2) ⊗ Tr_i ρ`. Its matrix entries are
`[x i = y i] * (1 / 2) * ∑ c, ρ (x[i ↦ c]) (y[i ↦ c])`. -/
noncomputable def twirl (i : ι) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ where
  toFun ρ := Matrix.of fun x y => if x i = y i then avg i ρ x y else 0
  map_add' ρ σ := by
    ext x y
    by_cases h : x i = y i <;> simp [h, avg, sum_add_distrib, mul_add]
  map_smul' c ρ := by
    ext x y
    by_cases h : x i = y i <;> simp [h, avg, mul_sum, mul_left_comm]

omit [Fintype ι] in
theorem twirl_apply (i : ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (x y : ι → ZMod 2) :
    twirl i ρ x y = if x i = y i then avg i ρ x y else 0 := rfl

omit [Fintype ι] in
/-- The twirl is idempotent. -/
theorem twirl_twirl (i : ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    twirl i (twirl i ρ) = twirl i ρ := by
  ext x y
  simp only [twirl_apply, avg, Function.update_self, ↓reduceIte, Function.update_idem]
  split_ifs
  · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  · rfl

omit [Fintype ι] in
/-- Twirls of different qubits commute. -/
theorem twirl_comm (i j : ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    twirl i (twirl j ρ) = twirl j (twirl i ρ) := by
  by_cases hij : i = j
  · subst hij; rfl
  ext x y
  simp only [twirl_apply, avg, Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij]
  by_cases hi : x i = y i <;> by_cases hj : x j = y j <;> simp only [hi, hj, ↓reduceIte,
    mul_zero, sum_const_zero]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [Function.update_comm hij, Function.update_comm hij]

/-- The twirl fixes the identity. -/
theorem twirl_one (i : ι) : twirl i (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
  ext x y
  rw [twirl_apply]
  by_cases h : x i = y i
  · have hupd : ∀ c, (Function.update x i c = Function.update y i c) ↔ x = y := by
      intro c
      constructor
      · intro e
        funext k
        by_cases hk : k = i
        · subst hk; exact h
        · simpa [Function.update_of_ne hk] using congrFun e k
      · rintro rfl; rfl
    simp only [h, ↓reduceIte, avg, Matrix.one_apply, hupd]
    split_ifs
    · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring
    · simp
  · have hxy : x ≠ y := fun e => h (congrFun e i)
    simp [h, hxy]

/-- The twirl preserves the trace. -/
theorem trace_twirl (i : ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (twirl i ρ).trace = ρ.trace := by
  simp only [trace, diag_apply, twirl_apply, ↓reduceIte, avg, ← mul_sum]
  rw [sum_sum_update i fun z => ρ z z]
  ring

/-- **The twirl is an orthogonal projection** for the Hilbert-Schmidt inner product: Pythagoras'
theorem for `ρ = twirl ρ + (ρ - twirl ρ)`. -/
theorem hsNormSq_eq_twirl_add (i : ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    hsNormSq ρ = hsNormSq (twirl i ρ) + hsNormSq (ρ - twirl i ρ) := by
  have hcross : ∑ x, ∑ y, twirl i ρ x y * (starRingEnd ℂ) ((ρ - twirl i ρ) x y) = 0 := by
    have hAx : ∀ x y, twirl i ρ x y * (starRingEnd ℂ) ((ρ - twirl i ρ) x y) =
        if x i = y i then avg i ρ x y * (starRingEnd ℂ) (ρ x y - avg i ρ x y) else 0 := by
      intro x y
      by_cases h : x i = y i <;> simp [h, twirl_apply]
    simp_rw [hAx]
    have h2 := sum_diag_update i fun x y => avg i ρ x y * (starRingEnd ℂ) (ρ x y - avg i ρ x y)
    have hzero : ∀ x y, (if x i = y i then ∑ c, avg i ρ (Function.update x i c)
        (Function.update y i c) * (starRingEnd ℂ) (ρ (Function.update x i c)
          (Function.update y i c) - avg i ρ (Function.update x i c) (Function.update y i c))
        else 0) = 0 := by
      intro x y
      split_ifs
      · simp only [avg_update, map_sub, mul_sub, sum_sub_distrib, ← mul_sum, ← map_sum]
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        have : ∑ c, ρ (Function.update x i c) (Function.update y i c) = 2 * avg i ρ x y := by
          simp only [avg]; ring
        rw [this, map_mul]
        push_cast
        simp
      · rfl
    simp only [hzero, sum_const_zero] at h2
    have h2' : (2 : ℂ) * ∑ x, ∑ y, (if x i = y i then
        avg i ρ x y * (starRingEnd ℂ) (ρ x y - avg i ρ x y) else 0) = 0 := h2.symm
    simpa using h2'
  have hsplit : ∀ x y, Complex.normSq (ρ x y) = Complex.normSq (twirl i ρ x y) +
      Complex.normSq ((ρ - twirl i ρ) x y) +
        2 * (twirl i ρ x y * (starRingEnd ℂ) ((ρ - twirl i ρ) x y)).re := by
    intro x y
    rw [← Complex.normSq_add, Matrix.sub_apply, add_sub_cancel]
  simp only [hsNormSq, hsplit, sum_add_distrib, ← mul_sum, ← Complex.re_sum, hcross,
    Complex.zero_re, mul_zero, add_zero]

end Twirl

/-! ## Depolarizing noise on every qubit: Theorem 15.4 -/

section Depolarizing

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The depolarizing channel on the qubit `i` in the form used in the proof of Theorem 15.4:
`ρ ↦ (1 - q) ρ + q (I / 2 ⊗ Tr_i ρ)` with `q = 4 p / 3` (Gottesman, eq. (15.9)); see
`map_siteKraus_depolarizingChannel` for the identification with the channel of eq. (1.20). -/
noncomputable def depolSite (q : ℝ) (i : ι) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ((1 - q : ℝ) : ℂ) • LinearMap.id + (q : ℂ) • twirl i

omit [Fintype ι] in
theorem depolSite_apply (q : ℝ) (i : ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    depolSite q i X = ((1 - q : ℝ) : ℂ) • X + (q : ℂ) • twirl i X := rfl

omit [Fintype ι] in
theorem twirl_depolSite (q : ℝ) (i j : ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    twirl i (depolSite q j X) = depolSite q j (twirl i X) := by
  rw [depolSite_apply, depolSite_apply, map_add, map_smul, map_smul, twirl_comm]

omit [Fintype ι] in
theorem twirl_depolSite_self (q : ℝ) (i : ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    twirl i (depolSite q i X) = twirl i X := by
  rw [depolSite_apply, map_add, map_smul, map_smul, twirl_twirl, ← add_smul]
  push_cast
  simp

/-- The squared Hilbert-Schmidt norm after depolarizing the qubit `i`: the component that
does not depend on qubit `i` is kept and the rest is shrunk by `1 - q`. -/
theorem hsNormSq_depolSite (q : ℝ) (i : ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    hsNormSq (depolSite q i X) = hsNormSq (twirl i X) + (1 - q) ^ 2 * hsNormSq (X - twirl i X) := by
  rw [hsNormSq_eq_twirl_add i (depolSite q i X), twirl_depolSite_self, ← hsNormSq_smul]
  congr 2
  rw [depolSite_apply, smul_sub]
  push_cast
  module

/-- Depolarizing a qubit does not increase the Hilbert-Schmidt norm when `0 ≤ q ≤ 2`. -/
theorem hsNormSq_depolSite_le {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (i : ι)
    (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : hsNormSq (depolSite q i X) ≤ hsNormSq X := by
  rw [hsNormSq_depolSite, hsNormSq_eq_twirl_add i X]
  have h1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
  have := hsNormSq_nonneg (X - twirl i X)
  nlinarith

/-- Depolarizing the qubits of the list `l`, the first one first. -/
noncomputable def depolList (q : ℝ) :
    List ι → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ
  | [] => LinearMap.id
  | i :: l => (depolList q l).comp (depolSite q i)

/-- Twirling the qubits of the list `l`. -/
noncomputable def twirlList :
    List ι → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ
  | [] => LinearMap.id
  | i :: l => (twirlList l).comp (twirl i)

omit [Fintype ι] in
theorem twirl_depolList (q : ℝ) (i : ι) :
    ∀ (l : List ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ),
      twirl i (depolList q l X) = depolList q l (twirl i X)
  | [], _ => rfl
  | j :: l, X => by
    simp only [depolList, LinearMap.comp_apply]
    rw [twirl_depolList q i l, twirl_depolSite]

omit [Fintype ι] in
theorem twirl_twirlList (i : ι) :
    ∀ (l : List ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ),
      twirl i (twirlList l X) = twirlList l (twirl i X)
  | [], _ => rfl
  | j :: l, X => by
    simp only [twirlList, LinearMap.comp_apply]
    rw [twirl_twirlList i l, twirl_comm]

theorem hsNormSq_depolList_le {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    ∀ (l : List ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ),
      hsNormSq (depolList q l X) ≤ hsNormSq X
  | [], _ => le_rfl
  | i :: l, X => (hsNormSq_depolList_le hq0 hq2 l _).trans (hsNormSq_depolSite_le hq0 hq2 i X)

/-- **The contraction lemma** behind Theorem 15.4: if twirling all the qubits of `l` kills `X`,
depolarizing them shrinks the Hilbert-Schmidt norm of `X` by at least the factor `1 - q`. The
twirls are commuting orthogonal projections, and every component of `X` is shrunk by `1 - q`
for each qubit on which it depends. -/
theorem hsNormSq_depolList_le_of_twirlList_eq_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (l : List ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ), twirlList l X = 0 →
      hsNormSq (depolList q l X) ≤ (1 - q) ^ 2 * hsNormSq X
  | [], X, hX => by
    simp only [twirlList, LinearMap.id_apply] at hX
    subst hX
    simp [depolList, hsNormSq_zero]
  | i :: l, X, hX => by
    set a := twirl i X with ha
    set b := X - twirl i X with hb
    have hX' : depolSite q i X = a + ((1 - q : ℝ) : ℂ) • b := by
      rw [depolSite_apply, ha, hb]; module
    have hta : twirl i (depolList q l a) = depolList q l a := by
      rw [twirl_depolList, ha, twirl_twirl]
    have htb : twirl i (depolList q l b) = 0 := by
      rw [twirl_depolList, hb, map_sub, twirl_twirl, sub_self, map_zero]
    set Y := depolList q l a + ((1 - q : ℝ) : ℂ) • depolList q l b with hY
    have hYt : twirl i Y = depolList q l a := by
      rw [hY, map_add, map_smul, hta, htb, smul_zero, add_zero]
    have hYs : Y - twirl i Y = ((1 - q : ℝ) : ℂ) • depolList q l b := by
      rw [hYt, hY, add_sub_cancel_left]
    have hIH : hsNormSq (depolList q l a) ≤ (1 - q) ^ 2 * hsNormSq a :=
      hsNormSq_depolList_le_of_twirlList_eq_zero hq0 hq1 l a (by simpa [twirlList] using hX)
    have hb' : hsNormSq (depolList q l b) ≤ hsNormSq b :=
      hsNormSq_depolList_le (by linarith) (by linarith) l b
    have hsq : 0 ≤ (1 - q) ^ 2 := sq_nonneg _
    calc hsNormSq (depolList q (i :: l) X) = hsNormSq Y := by
          simp only [depolList, LinearMap.comp_apply, hX', map_add, map_smul, hY]
      _ = hsNormSq (depolList q l a) + (1 - q) ^ 2 * hsNormSq (depolList q l b) := by
          rw [hsNormSq_eq_twirl_add i Y, hYs, hYt, hsNormSq_smul]
      _ ≤ (1 - q) ^ 2 * hsNormSq a + (1 - q) ^ 2 * hsNormSq b := by gcongr
      _ = (1 - q) ^ 2 * hsNormSq X := by rw [hsNormSq_eq_twirl_add i X]; ring

/-! ### Twirling every qubit -/

omit [Fintype ι] in
theorem twirl_twirlList_of_mem (i : ι) :
    ∀ (l : List ι), i ∈ l → ∀ X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ,
      twirl i (twirlList l X) = twirlList l X
  | [], h, _ => absurd h List.not_mem_nil
  | j :: l, h, X => by
    simp only [twirlList, LinearMap.comp_apply]
    rcases List.mem_cons.mp h with rfl | h
    · rw [twirl_twirlList, twirl_twirl]
    · exact twirl_twirlList_of_mem i l h _

theorem trace_twirlList :
    ∀ (l : List ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ), (twirlList l X).trace = X.trace
  | [], _ => rfl
  | i :: l, X => by
    simp only [twirlList, LinearMap.comp_apply]
    rw [trace_twirlList l, trace_twirl]

theorem trace_depolList (q : ℝ) :
    ∀ (l : List ι) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ), (depolList q l X).trace = X.trace
  | [], _ => rfl
  | i :: l, X => by
    simp only [depolList, LinearMap.comp_apply]
    rw [trace_depolList q l, depolSite_apply, trace_add, trace_smul, trace_smul, trace_twirl,
      smul_eq_mul, smul_eq_mul, ← add_mul]
    push_cast
    ring

theorem depolList_smul_one (q : ℝ) (c : ℂ) :
    ∀ l : List ι, depolList q l (c • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) = c • 1
  | [] => rfl
  | i :: l => by
    simp only [depolList, LinearMap.comp_apply]
    rw [depolSite_apply, map_smul, twirl_one, smul_comm _ c, smul_comm (q : ℂ) c, ← smul_add,
      ← add_smul]
    push_cast
    rw [sub_add_cancel, one_smul]
    exact depolList_smul_one q c l

/-- A matrix fixed by the twirl of every qubit is a multiple of the identity. -/
theorem eq_smul_one_of_forall_twirl_eq {Y : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (h : ∀ i, twirl i Y = Y) : Y = Y 0 0 • 1 := by
  have hoff : ∀ x y, x ≠ y → Y x y = 0 := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact hxy (funext hc)
    rw [← h i, twirl_apply]
    simp [hi]
  have hupd : ∀ x i c, Y (Function.update x i c) (Function.update x i c) = Y x x := by
    intro x i c
    calc Y (Function.update x i c) (Function.update x i c)
        = twirl i Y (Function.update x i c) (Function.update x i c) := by rw [h i]
      _ = avg i Y (Function.update x i c) (Function.update x i c) := by simp [twirl_apply]
      _ = avg i Y x x := avg_update i Y x x c
      _ = twirl i Y x x := by simp [twirl_apply]
      _ = Y x x := by rw [h i]
  have hdiag : ∀ x, Y x x = Y 0 0 := by
    intro x
    have key : ∀ S : Finset ι, Y (fun j => if j ∈ S then x j else 0)
        (fun j => if j ∈ S then x j else 0) = Y 0 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a S ha ih =>
        have hfun : (fun j => if j ∈ insert a S then x j else 0) =
            Function.update (fun j => if j ∈ S then x j else 0) a (x a) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp
          · simp [hj]
        rw [hfun, hupd, ih]
    simpa using key univ
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [hdiag]
  · simp [hoff x y hxy, hxy]

/-- The list of all the qubits. -/
noncomputable def allQubits : List ι := (univ : Finset ι).toList

omit [DecidableEq ι] in
theorem mem_allQubits (i : ι) : i ∈ (allQubits : List ι) := by simp [allQubits]

/-- The number of basis states, `2 ^ n`. -/
theorem card_basis : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
  simp [ZMod.card]

/-- Twirling every qubit replaces a matrix by the multiple of the identity with the same trace:
`X ↦ (Tr X / 2 ^ n) I`. -/
theorem twirlList_allQubits (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    twirlList allQubits X = (X.trace / Fintype.card (ι → ZMod 2)) • 1 := by
  set Y := twirlList allQubits X
  have hY : Y = Y 0 0 • 1 :=
    eq_smul_one_of_forall_twirl_eq fun i => twirl_twirlList_of_mem i _ (mem_allQubits i) X
  have htr : Y.trace = X.trace := trace_twirlList _ X
  have hN : (Fintype.card (ι → ZMod 2) : ℂ) ≠ 0 := by
    rw [card_basis]; push_cast; exact pow_ne_zero _ two_ne_zero
  rw [hY, trace_smul, trace_one, smul_eq_mul] at htr
  rw [hY, ← htr, mul_div_cancel_right₀ _ hN]

/-- The maximally mixed state `I / 2 ^ n` of the register. -/
noncomputable def maxMixed : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ((Fintype.card (ι → ZMod 2) : ℂ)⁻¹) • 1

theorem trace_maxMixed : (maxMixed : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).trace = 1 := by
  have hN : (Fintype.card (ι → ZMod 2) : ℂ) ≠ 0 := by
    rw [card_basis]; push_cast; exact pow_ne_zero _ two_ne_zero
  rw [maxMixed, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hN]

/-- The Hilbert-Schmidt distance to the maximally mixed state of a matrix of trace one is its
purity minus the minimal purity: `‖ρ - I / 2 ^ n‖² = Tr (ρᴴ ρ) - 1 / 2 ^ n`. -/
theorem hsNormSq_sub_maxMixed {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (htr : ρ.trace = 1) :
    hsNormSq (ρ - maxMixed) = hsNormSq ρ - (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ := by
  set N : ℝ := (Fintype.card (ι → ZMod 2) : ℝ)
  have hN : N ≠ 0 := by
    simp only [N, card_basis]; push_cast; exact pow_ne_zero _ two_ne_zero
  have hre : ∑ x, (ρ x x).re = 1 := by
    have := congrArg Complex.re htr
    simpa [trace, Complex.re_sum] using this
  have hentry : ∀ x y, Complex.normSq ((ρ - (maxMixed : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ))
      x y) = Complex.normSq (ρ x y) +
      if x = y then N⁻¹ ^ 2 - 2 * N⁻¹ * (ρ x x).re else 0 := by
    intro x y
    simp only [maxMixed, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    split_ifs with h
    · subst h
      have : ((Fintype.card (ι → ZMod 2) : ℂ))⁻¹ = ((N⁻¹ : ℝ) : ℂ) := by simp [N]
      rw [this, Complex.normSq_sub, Complex.normSq_ofReal]
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      ring
    · simp
  simp only [hsNormSq, hentry, sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_sub_distrib, ← mul_sum, hre, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **One step of a closed noisy system** (Gottesman, proof of Theorem 15.4): after an arbitrary
unitary `U` on the whole register followed by depolarizing noise of strength `q = 4 p / 3` on
every qubit, the Hilbert-Schmidt distance of a state of trace one to the maximally mixed state
has shrunk by at least the factor `(1 - q) ^ 2`. -/
theorem hsNormSq_step_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (htr : ρ.trace = 1) :
    hsNormSq (depolList q allQubits (U * ρ * Uᴴ) - maxMixed) ≤
      (1 - q) ^ 2 * hsNormSq (ρ - maxMixed) := by
  have hmm : U * maxMixed * Uᴴ = maxMixed := by
    rw [maxMixed, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU']
  have hlin : depolList q allQubits (U * ρ * Uᴴ) - maxMixed =
      depolList q allQubits (U * (ρ - maxMixed) * Uᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmm, map_sub]
    congr 1
    exact (depolList_smul_one q _ allQubits).symm
  have htr0 : (U * (ρ - maxMixed) * Uᴴ).trace = 0 := by
    rw [trace_unitary_conj hU, trace_sub, htr, trace_maxMixed, sub_self]
  rw [hlin, ← hsNormSq_unitary_conj hU (ρ - maxMixed)]
  refine hsNormSq_depolList_le_of_twirlList_eq_zero hq0 hq1 _ _ ?_
  rw [twirlList_allQubits, htr0, zero_div, zero_smul]

/-- The state of a closed system after `t` time steps: at time step `t` the unitary `U t` acts
on the whole register, then every qubit is depolarized. -/
noncomputable def evolve (q : ℝ) (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ
  | 0 => ρ₀
  | t + 1 => depolList q allQubits (U t * evolve q U ρ₀ t * (U t)ᴴ)

@[simp] theorem evolve_zero (q : ℝ) (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : evolve q U ρ₀ 0 = ρ₀ := rfl

theorem trace_evolve (q : ℝ) {U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : ∀ t, (U t)ᴴ * U t = 1) {ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (htr : ρ₀.trace = 1) : ∀ t, (evolve q U ρ₀ t).trace = 1
  | 0 => htr
  | t + 1 => by
    rw [evolve, trace_depolList, trace_unitary_conj (hU t), trace_evolve q hU htr t]

/-- **Theorem 15.4, Hilbert-Schmidt form**: in a closed system of qubits in which every time
step is an arbitrary unitary on the whole register followed by depolarizing noise of strength
`q = 4 p / 3` on every qubit, the state approaches the maximally mixed state exponentially fast:
`‖ρ_t - I / 2 ^ n‖² ≤ (1 - q) ^ (2 t) ‖ρ_0 - I / 2 ^ n‖²`. -/
theorem hsNormSq_evolve_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hU' : ∀ t, U t * (U t)ᴴ = 1) {ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (htr : ρ₀.trace = 1) :
    ∀ t, hsNormSq (evolve q U ρ₀ t - maxMixed) ≤ (1 - q) ^ (2 * t) * hsNormSq (ρ₀ - maxMixed)
  | 0 => by simp
  | t + 1 => by
    calc hsNormSq (evolve q U ρ₀ (t + 1) - maxMixed)
        ≤ (1 - q) ^ 2 * hsNormSq (evolve q U ρ₀ t - maxMixed) :=
          hsNormSq_step_le hq0 hq1 (hU t) (hU' t) (trace_evolve q hU htr t)
      _ ≤ (1 - q) ^ 2 * ((1 - q) ^ (2 * t) * hsNormSq (ρ₀ - maxMixed)) :=
          mul_le_mul_of_nonneg_left (hsNormSq_evolve_le hq0 hq1 hU hU' htr t) (sq_nonneg _)
      _ = (1 - q) ^ (2 * (t + 1)) * hsNormSq (ρ₀ - maxMixed) := by ring

/-- **Theorem 15.4, purity form**: the purity `Tr (ρ_tᴴ ρ_t)` of the closed system approaches its
minimum `1 / 2 ^ n` exponentially fast:
`Tr ρ_t² - 1 / 2 ^ n ≤ (1 - q) ^ (2 t) (Tr ρ_0² - 1 / 2 ^ n)`. -/
theorem purity_evolve_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hU' : ∀ t, U t * (U t)ᴴ = 1) {ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (htr : ρ₀.trace = 1) (t : ℕ) :
    hsNormSq (evolve q U ρ₀ t) - (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ ≤
      (1 - q) ^ (2 * t) * (hsNormSq ρ₀ - (Fintype.card (ι → ZMod 2) : ℝ)⁻¹) := by
  have h := hsNormSq_evolve_le hq0 hq1 hU hU' htr t
  rwa [hsNormSq_sub_maxMixed (trace_evolve q hU htr t), hsNormSq_sub_maxMixed htr] at h

/-- **The output is nearly random** (Gottesman, consequence of Theorem 15.4): every diagonal
entry of the state at time `t`, the probability of the corresponding outcome of a final
measurement in the computational basis, is within `(1 - q) ^ t ‖ρ_0 - I / 2 ^ n‖` of the uniform
probability `1 / 2 ^ n`. -/
theorem normSq_diag_evolve_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hU' : ∀ t, U t * (U t)ᴴ = 1) {ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (htr : ρ₀.trace = 1) (t : ℕ) (x : ι → ZMod 2) :
    Complex.normSq (evolve q U ρ₀ t x x - (Fintype.card (ι → ZMod 2) : ℂ)⁻¹) ≤
      (1 - q) ^ (2 * t) * hsNormSq (ρ₀ - maxMixed) := by
  refine le_trans ?_ (hsNormSq_evolve_le hq0 hq1 hU hU' htr t)
  have := entry_normSq_le_hsNormSq (evolve q U ρ₀ t - maxMixed) x x
  simpa [maxMixed] using this

/-- For noise of positive strength the distance to the maximally mixed state tends to zero: no
information survives in a closed system with depolarizing noise (Gottesman, Theorem 15.4). -/
theorem tendsto_hsNormSq_evolve {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hU' : ∀ t, U t * (U t)ᴴ = 1) {ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (htr : ρ₀.trace = 1) :
    Filter.Tendsto (fun t => hsNormSq (evolve q U ρ₀ t - maxMixed)) Filter.atTop (nhds 0) := by
  have hr0 : 0 ≤ (1 - q) ^ 2 := sq_nonneg _
  have hr1 : (1 - q) ^ 2 < 1 := by nlinarith
  have hlim : Filter.Tendsto (fun t : ℕ => ((1 - q) ^ 2) ^ t * hsNormSq (ρ₀ - maxMixed))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
      (hsNormSq (ρ₀ - maxMixed))
  refine squeeze_zero (fun t => hsNormSq_nonneg _) (fun t => ?_) hlim
  rw [← pow_mul]
  exact hsNormSq_evolve_le hq0.le hq1 hU hU' htr t

end Depolarizing

/-! ### The depolarizing channel of eq. (1.20) on one qubit of a register -/

section SiteChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The one-qubit matrix `K` acting on the qubit `i` of the register, with the identity on the
other qubits. -/
def siteOp (i : ι) (K : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y => if Function.update x i 0 = Function.update y i 0 then K (x i) (y i) else 0

/-- The one-qubit channel `K` acting on the qubit `i` of the register. -/
def siteKraus (i : ι) (K : KrausFamily (ZMod 2) (ZMod 2)) :
    KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  ⟨K.Index, fun k => siteOp i (K.op k)⟩

/-- The basis states that agree with `x` except possibly at `i`. -/
theorem sum_agree (i : ι) (x : ι → ZMod 2) (G : (ι → ZMod 2) → ℂ) :
    ∑ u, (if Function.update x i 0 = Function.update u i 0 then G u else 0) =
      ∑ a, G (Function.update x i a) := by
  have hfilter : (univ.filter fun u => Function.update x i 0 = Function.update u i 0) =
      univ.image (fun a => Function.update x i a) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨u i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have := congrFun h j
        simpa [Function.update_of_ne hj] using this
    · rintro ⟨a, rfl⟩
      simp
  rw [← sum_filter, hfilter, sum_image fun a _ b _ h => by simpa using congrFun h i]

/-- The entries of `K_i ρ L_iᴴ` for one-qubit matrices `K`, `L` acting on the qubit `i`. -/
theorem siteOp_mul_mul_conjTranspose_apply (i : ι) (K L : Matrix (ZMod 2) (ZMod 2) ℂ)
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (x y : ι → ZMod 2) :
    (siteOp i K * ρ * (siteOp i L)ᴴ) x y =
      ∑ a, ∑ b, K (x i) a * star (L (y i) b) *
        ρ (Function.update x i a) (Function.update y i b) := by
  have h1 : ∀ v, (siteOp i K * ρ) x v = ∑ a, K (x i) a * ρ (Function.update x i a) v := by
    intro v
    rw [Matrix.mul_apply]
    simp only [siteOp, of_apply, ite_mul, zero_mul]
    rw [sum_agree i x fun u => K (x i) (u i) * ρ u v]
    simp
  rw [Matrix.mul_apply]
  simp_rw [h1]
  simp only [conjTranspose_apply, siteOp, of_apply]
  have h2 : ∀ v, (∑ a, K (x i) a * ρ (Function.update x i a) v) *
      star (if Function.update y i 0 = Function.update v i 0 then L (y i) (v i) else 0) =
      if Function.update y i 0 = Function.update v i 0 then
        (∑ a, K (x i) a * ρ (Function.update x i a) v) * star (L (y i) (v i)) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [h2]
  rw [sum_agree i y fun v => (∑ a, K (x i) a * ρ (Function.update x i a) v) *
    star (L (y i) (v i))]
  simp only [Function.update_self, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem mixture_op_mul_star {α β κ : Type} [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (U : κ → Matrix β α ℂ) (k : κ) (x x' : β) (y y' : α) :
    (KrausFamily.mixture w U).op k x y * star ((KrausFamily.mixture w U).op k x' y') =
      (w k : ℂ) * (U k x y * star (U k x' y')) := by
  change ((((√(w k) : ℝ) : ℂ) • U k) x y) * star ((((√(w k) : ℝ) : ℂ) • U k) x' y') = _
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  have : ((√(w k) : ℝ) : ℂ) * ((√(w k) : ℝ) : ℂ) = (w k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]
  rw [← this]
  ring

/-- The Kraus operators of the depolarizing channel satisfy
`∑ₖ Kₖ(u, a) conj Kₖ(v, b) = (1 - 4p/3) [u = a][v = b] + (2p/3) [u = v][a = b]`: this is the
statement `D_p(ρ) = (1 - 4p/3) ρ + (4p/3) I / 2` of the book, in coordinates. -/
theorem depolarizing_op_mul_star_sum {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (u a v b : ZMod 2) :
    ∑ k, (depolarizingChannel p).op k u a * star ((depolarizingChannel p).op k v b) =
      ((1 - 4 * p / 3 : ℝ) : ℂ) * (if u = a ∧ v = b then 1 else 0) +
        ((2 * p / 3 : ℝ) : ℂ) * (if u = v ∧ a = b then 1 else 0) := by
  have hw : ∀ k, 0 ≤ (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) k := fun k ↦ by
    fin_cases k <;> simp <;> linarith
  change ∑ k : Fin 4, (KrausFamily.mixture ![1 - p, p / 3, p / 3, p / 3]
      ![1, pauliX, pauliY, pauliZ]).op k u a * star ((KrausFamily.mixture
        ![1 - p, p / 3, p / 3, p / 3] ![1, pauliX, pauliY, pauliZ]).op k v b) = _
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  simp_rw [mixture_op_mul_star hw]
  rw [Fin.sum_univ_four]
  rcases F2.eq_zero_or_eq_one u with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, F2.sum_univ_two, h11] <;> ring_nf

/-- **The depolarizing channel (eq. (1.20)) on the qubit `i` of a register** is
`ρ ↦ (1 - 4p/3) ρ + (4p/3) (I / 2 ⊗ Tr_i ρ)`, the map `depolSite (4 p / 3) i` of the proof of
Theorem 15.4 (Gottesman, eq. (15.9)). -/
theorem map_siteKraus_depolarizingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ι)
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (siteKraus i (depolarizingChannel p)).map ρ = depolSite (4 * p / 3) i ρ := by
  ext x y
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change ∑ k, (siteOp i ((depolarizingChannel p).op k) * ρ *
    (siteOp i ((depolarizingChannel p).op k))ᴴ) x y = _
  simp_rw [siteOp_mul_mul_conjTranspose_apply]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ (α := (depolarizingChannel p).Index)), ← sum_mul,
    depolarizing_op_mul_star_sum hp hp1]
  rw [depolSite_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, twirl_apply]
  by_cases h : x i = y i
  · have hx : Function.update x i (y i) = x := by rw [← h]; exact update_self_eq i x
    simp [h, hx, avg, ite_and, add_mul, sum_add_distrib, mul_sum]
    ring_nf
  · simp [h, ite_and]

/-- The depolarizing channel of eq. (1.20) applied to the qubits of the list `l` in turn. -/
noncomputable def depolarizeAll (p : ℝ) :
    List ι → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ
  | [] => id
  | i :: l => fun ρ => depolarizeAll p l ((siteKraus i (depolarizingChannel p)).map ρ)

theorem depolarizeAll_eq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (l : List ι) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ),
      depolarizeAll p l ρ = depolList (4 * p / 3) l ρ
  | [], _ => rfl
  | i :: l, ρ => by
    simp only [depolarizeAll, depolList, LinearMap.comp_apply]
    rw [depolarizeAll_eq hp hp1 l, map_siteKraus_depolarizingChannel hp hp1]

/-- **Theorem 15.4** (Gottesman, Section 15.4.2). In a closed system of `n` qubits in which
every time step is an arbitrary unitary `U t` on the whole register followed by the depolarizing
channel with error probability `p ≤ 3 / 4` on each qubit, the state approaches the maximally
mixed state exponentially fast in time:
`‖ρ_t - I / 2 ^ n‖² ≤ (1 - 4p/3) ^ (2 t) ‖ρ_0 - I / 2 ^ n‖²`, in the Hilbert-Schmidt norm.

**Book comparison:** the book measures the distance by the entropy deficit `n - S(ρ_t)` and
obtains the factor `1 - 4p/3` per step for it; here the distance is the Hilbert-Schmidt norm,
with the same factor per step for the norm (squared, for the squared norm). -/
theorem closedSystem_depolarizing {p : ℝ} (hp : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hU' : ∀ t, U t * (U t)ᴴ = 1) (ρ : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (hρ : ∀ t, ρ (t + 1) = depolarizeAll p allQubits (U t * ρ t * (U t)ᴴ))
    (htr : (ρ 0).trace = 1) (t : ℕ) :
    hsNormSq (ρ t - maxMixed) ≤ (1 - 4 * p / 3) ^ (2 * t) * hsNormSq (ρ 0 - maxMixed) := by
  have hev : ∀ t, ρ t = evolve (4 * p / 3) U (ρ 0) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hρ, depolarizeAll_eq hp (by linarith), ih]; rfl
  rw [hev t]
  exact hsNormSq_evolve_le (by positivity) (by linarith) hU hU' htr t

end SiteChannel

/-! ## Unital noise cannot purify; non-unital noise can (Section 15.4.3) -/

section OtherModels

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Unital noise does not increase purity**: a mixture of unitaries (a random-unitary channel,
such as any Pauli channel) does not increase the Hilbert-Schmidt norm. -/
theorem hsNormSq_map_mixture_le {κ : Type} [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) {U : κ → Matrix α α ℂ} (hU : ∀ k, (U k)ᴴ * U k = 1)
    (ρ : Matrix α α ℂ) : hsNormSq ((KrausFamily.mixture w U).map ρ) ≤ hsNormSq ρ := by
  rw [KrausFamily.map_mixture hw]
  calc hsNormSq (∑ k, (w k : ℂ) • (U k * ρ * (U k)ᴴ))
      ≤ ∑ k, w k * hsNormSq (U k * ρ * (U k)ᴴ) := hsNormSq_sum_le hw hw1 _
    _ = ∑ k, w k * hsNormSq ρ := by simp_rw [hsNormSq_unitary_conj (hU _)]
    _ = hsNormSq ρ := by rw [← sum_mul, hw1, one_mul]

/-- A mixture of unitaries is unital: it fixes the identity. -/
theorem map_mixture_one {κ : Type} [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) {U : κ → Matrix α α ℂ} (hU : ∀ k, U k * (U k)ᴴ = 1) :
    (KrausFamily.mixture w U).map 1 = 1 := by
  rw [KrausFamily.map_mixture hw]
  simp_rw [Matrix.mul_one, hU, ← sum_smul]
  rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

/-- **No fresh ancillas from unitaries and unital noise** (Gottesman, Sections 15.4.1 and 15.4.3):
alternating arbitrary unitaries with random-unitary noise channels never increases the purity
of the state, so no pure (cold) ancilla can ever be produced from a mixed one. -/
theorem hsNormSq_unital_evolve_le {κ : Type} [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) {V : κ → Matrix α α ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1)
    (U : ℕ → Matrix α α ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1) (ρ : ℕ → Matrix α α ℂ)
    (hρ : ∀ t, ρ (t + 1) = (KrausFamily.mixture w V).map (U t * ρ t * (U t)ᴴ)) :
    ∀ t, hsNormSq (ρ t) ≤ hsNormSq (ρ 0)
  | 0 => le_rfl
  | t + 1 => by
    rw [hρ]
    refine (hsNormSq_map_mixture_le hw hw1 hV _).trans ?_
    rw [hsNormSq_unitary_conj (hU t)]
    exact hsNormSq_unital_evolve_le hw hw1 hV U hU ρ hρ t

/-- The dephasing channel fixes every classical state: a diagonal density matrix, such as an
ancilla prepared in `|0⟩`, is left unchanged (Gottesman, Section 15.4.3). -/
theorem map_dephasingChannel_of_diagonal {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (ZMod 2) (ZMod 2) ℂ} (hρ : ∀ a b, a ≠ b → ρ a b = 0) :
    (dephasingChannel p).map ρ = ρ := by
  rw [map_dephasingChannel hp hp1]
  have h01 : ρ 0 1 = 0 := hρ 0 1 (by decide)
  have h10 : ρ 1 0 = 0 := hρ 1 0 (by decide)
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [pauliZ, Matrix.mul_apply, h01, h10, Matrix.diagonal_apply] <;> ring

/-- The dephasing channel is unital. -/
theorem map_dephasingChannel_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (dephasingChannel p).map 1 = 1 :=
  map_dephasingChannel_of_diagonal hp hp1 fun a b h => by simp [h]

/-- The amplitude damping channel as a sum of two conjugations. -/
theorem map_amplitudeDampingChannel {p : ℝ} (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (amplitudeDampingChannel p).map ρ =
      (Matrix.diagonal fun a ↦ if a = 0 then 1 else ((√(1 - p) : ℝ) : ℂ)) * ρ *
        (Matrix.diagonal fun a ↦ if a = 0 then 1 else ((√(1 - p) : ℝ) : ℂ))ᴴ +
      (((√p : ℝ) : ℂ) • Matrix.single (0 : ZMod 2) (1 : ZMod 2) (1 : ℂ)) * ρ *
        (((√p : ℝ) : ℂ) • Matrix.single (0 : ZMod 2) (1 : ZMod 2) (1 : ℂ))ᴴ := by
  rw [KrausFamily.map_apply]
  exact Fin.sum_univ_two _

/-- The entries of the amplitude damping channel (Gottesman, Definition 1.5): the excited
population decays by `1 - p`, the coherences by `√(1 - p)`, and the decayed population goes to
the ground state. -/
theorem map_amplitudeDampingChannel_apply {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (amplitudeDampingChannel p).map ρ 0 0 = ρ 0 0 + p * ρ 1 1 ∧
      (amplitudeDampingChannel p).map ρ 1 1 = (1 - p : ℝ) * ρ 1 1 ∧
      (amplitudeDampingChannel p).map ρ 0 1 = (√(1 - p) : ℝ) * ρ 0 1 ∧
      (amplitudeDampingChannel p).map ρ 1 0 = (√(1 - p) : ℝ) * ρ 1 0 := by
  have hs : ((√(1 - p) : ℝ) : ℂ) ^ 2 = 1 - (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hs' : ((√p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp]
  rw [map_amplitudeDampingChannel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, Complex.conj_ofReal]
    linear_combination ρ 1 1 * hs'
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, Complex.conj_ofReal]
    linear_combination ρ 1 1 * hs
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, Complex.conj_ofReal]
    ring
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, Complex.conj_ofReal]

/-- The amplitude damping channel is not unital: it maps the maximally mixed state to a state
that is not maximally mixed (Gottesman, Section 15.4.3). -/
theorem map_amplitudeDampingChannel_one_ne {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (amplitudeDampingChannel p).map 1 ≠ 1 := by
  intro h
  have := (map_amplitudeDampingChannel_apply hp.le hp1 1).2.1
  rw [h] at this
  simp only [one_apply_eq, mul_one] at this
  have h' := congrArg Complex.re this
  simp at h'
  linarith

/-- **Amplitude damping cools used ancillas** (Gottesman, Section 15.4.3): after `k` applications
of the amplitude damping channel the excited population is `(1 - p) ^ k` times the initial one,
and the population of `|0⟩` makes up the rest; the qubit relaxes exponentially fast to the pure
state `|0⟩`, whatever its initial state. -/
theorem amplitudeDamping_iterate {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) (k : ℕ) :
    ((amplitudeDampingChannel p).map^[k] ρ) 1 1 = ((1 - p : ℝ) : ℂ) ^ k * ρ 1 1 ∧
      ((amplitudeDampingChannel p).map^[k] ρ) 0 0 + ((amplitudeDampingChannel p).map^[k] ρ) 1 1
        = ρ 0 0 + ρ 1 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h0, h1, -, -⟩ := map_amplitudeDampingChannel_apply hp hp1
      ((amplitudeDampingChannel p).map^[k] ρ)
    rw [h0, h1, ← ih.2, ih.1]
    push_cast
    constructor <;> ring

/-- The excited population of an amplitude-damped qubit tends to zero. -/
theorem tendsto_amplitudeDamping_excited {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Filter.Tendsto (fun k => ((amplitudeDampingChannel p).map^[k] ρ) 1 1) Filter.atTop
      (nhds 0) := by
  simp_rw [fun k => (amplitudeDamping_iterate hp.le hp1 ρ k).1]
  have h : ‖((1 - p : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const (ρ 1 1)

/-- **A non-unital channel can purify**: complete amplitude damping (`p = 1`) is a reset; it maps
every state of trace one, the maximally mixed state included, to the pure state `|0⟩`, raising
its purity from `1 / 2` to `1`. Unital noise can never do this
(`hsNormSq_unital_evolve_le`). -/
theorem amplitudeDamping_one_reset {ρ : Matrix (ZMod 2) (ZMod 2) ℂ} (htr : ρ.trace = 1) :
    (amplitudeDampingChannel 1).map ρ = Matrix.single 0 0 1 := by
  obtain ⟨h0, h1, h01, h10⟩ := map_amplitudeDampingChannel_apply zero_le_one le_rfl ρ
  have htr' : ρ 0 0 + ρ 1 1 = 1 := by simpa [trace, sum_zmod2] using htr
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [h0]; simpa using htr'
  · rw [h01]; simp
  · rw [h10]; simp
  · rw [h1]; simp

end OtherModels

end FreshAncilla
