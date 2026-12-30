/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageBlocks
import FTQCLean.FT.Counting.MechanismFlags
import FTQCLean.FT.Counting.LeakageAmbiguity

/-!
# One leakage flag per group of four wires and lifetime window

A new decoder and finite-size estimate in the leakage model of
`LeakageThresholdDefs`. Report a single bit saying that some leak started
in a block of four wires over `ℓ` rounds. No further location or Pauli
information is available. The estimate minimizes the number of *unflagged*
blocks needed to explain the entire record.

The ordinary and leakage contributions to the geometric ratio are
`2 e Δ √((16ℓ+2)p)` and `4 e Δ ℓ pL`, with `Δ = 74`. They enter to
power `⌈L/2⌉`. For leakage alone this doubles the distance exponent
up to rounding and improves the sufficient rate by a constant factor
over blind block decoding.
-/

open Finset

namespace Toric.Extraction.Leakage.Flags

variable {L T ℓ : ℕ} {p pL : ℝ}

private def mark (hℓ : 1 ≤ ℓ) (x : Mech L T) : Bool × Block L T ℓ :=
  (x.isLeft, blockOf hℓ x)

/-- The first component records whether an ordinary fault (true) or a leak
(false) occurred in the block. Only the leak flags go to the decoder. -/
def marked (hℓ : 1 ≤ ℓ) (M : Finset (Mech L T)) : Finset (Bool × Block L T ℓ) :=
  M.image (mark hℓ)

/-- Exactly the blocks in which one or more leaks started. -/
def flags (hℓ : 1 ≤ ℓ) (M : Finset (Mech L T)) : Finset (Block L T ℓ) :=
  erasureSet (marked hℓ M)

/-- The flag input is computable from leakage events alone. -/
theorem mem_flags {hℓ : 1 ≤ ℓ} {M : Finset (Mech L T)} {b : Block L T ℓ} :
    b ∈ flags hℓ M ↔ ∃ x : Wire L × Fin T, Sum.inr x ∈ M ∧ blockOf hℓ (.inr x) = b := by
  rw [flags, mem_erasureSet, marked, mem_image]
  constructor
  · rintro ⟨i | x, h, he⟩
    · simp [mark] at he
    · exact ⟨x, h, congrArg Prod.snd he⟩
  · rintro ⟨x, h, he⟩
    exact ⟨.inr x, h, Prod.ext rfl he⟩

/-- Number of flag bits in the dense representation. -/
theorem flag_bits (L T ℓ : ℕ) :
    Fintype.card (Block L T ℓ) = L ^ 2 * ((T + ℓ - 1) / ℓ) := by
  simp [Block, Site, sq]

theorem projections (hℓ : 1 ≤ ℓ) (M : Finset (Mech L T)) :
    erasureSet (marked hℓ M) ∪ pauliSet (marked hℓ M) = M.image (blockOf hℓ) := by
  ext b
  rw [mem_union, mem_erasureSet, mem_pauliSet, marked, mem_image, mem_image, mem_image]
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩) <;> exact ⟨x, hx, congrArg Prod.snd he⟩
  · rintro ⟨i | x, hx, he⟩
    · exact Or.inr ⟨_, hx, Prod.ext rfl he⟩
    · exact Or.inl ⟨_, hx, Prod.ext rfl he⟩

private theorem link_bound (hℓ : 1 ≤ ℓ) (hp : 0 ≤ p) (hl : 0 ≤ pL)
    (a : Bool × Block L T ℓ) :
    linkRate (fun x => some (mark hℓ x)) (rate p pL) a ≤
      erasurePauliRate (4 * ℓ * pL) ((16 * ℓ + 2) * p) a := by
  rcases a with ⟨b, a⟩
  cases b
  · have h := block_linkRate_le hℓ a (p := 0) (by norm_num) hl
    simpa [linkRate, sum_filter, Fintype.sum_sum_type, rate, mark, blockRate] using h
  · have h := block_linkRate_le hℓ a hp (pL := 0) (by norm_num)
    simpa [linkRate, sum_filter, Fintype.sum_sum_type, rate, mark, blockRate] using h

variable {Ω : Type*} [Fintype Ω]

/-- Push the joint, possibly correlated, mechanism law to separate
flagged and unflagged block labels. One event produces only one label. -/
theorem noise (hℓ : 1 ≤ ℓ) (M : Ω → Finset (Mech L T)) (w : Ω → ℝ)
    (hp : 0 ≤ p) (hl : 0 ≤ pL)
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL)) :
    IsLocalStochastic (Mechanism.mechanismLaw (fun ω => marked hℓ (M ω)) w)
      (erasurePauliRate (4 * ℓ * pL) ((16 * ℓ + 2) * p)) := by
  let f := fun x : Mech L T => some (mark hℓ x)
  have eq (S : Finset (Mech L T)) : labelSet f S = marked hℓ S := by
    ext b
    simp [f, marked]
  have law : Mechanism.mechanismLaw (fun ω => marked hℓ (M ω)) w =
      pushWeight f (Mechanism.mechanismLaw M w) := by
    funext S
    unfold pushWeight Mechanism.mechanismLaw
    rw [sum_fiberwise_eq_sum_filter]
    simp [eq]
  rw [law]
  exact (hn.pushWeight f).mono (link_bound hℓ hp hl)

/-- Pauli recovery using only one flag per block and the ordinary record. -/
noncomputable def recover (hL : 2 ≤ L) (E : Finset (Block L T ℓ)) (rs : List (Anc L → F2)) :
    Pauli (Edge L) :=
  evolved (assignedRounds (Mechanism.Flagged.estimate hL (blockFootprint ℓ) E rs)) 1

/-- Ratio for simultaneous ordinary faults and heralded leaks. -/
noncomputable def ratio (ℓ : ℕ) (p pL : ℝ) : ℝ :=
  Real.exp 1 * 74 * (4 * ℓ * pL + 2 * Real.sqrt ((16 * ℓ + 2) * p))

theorem ratio_nonneg (hl : 0 ≤ pL) : 0 ≤ ratio ℓ p pL := by
  unfold ratio
  positivity

private theorem prefactor (hL : 2 ≤ L) (T ℓ : ℕ) :
    (Fintype.card (Block L T ℓ) : ℝ) / ((L + 1) / 2 : ℕ) / (Real.exp 1 * 74) ≤
      (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 100 := by
  have hd : (0 : ℝ) < ((L + 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (L + 1) / 2)
  have h : (L : ℝ) ≤ 2 * ((L + 1) / 2 : ℕ) := by exact_mod_cast (show L ≤ 2 * ((L + 1) / 2)
    by omega)
  have he : 200 ≤ Real.exp 1 * 74 := by linarith [Real.exp_one_gt_d9]
  rw [flag_bits, Nat.cast_mul, Nat.cast_pow, sq, ← div_mul_eq_div_div]
  calc
    _ ≤ 2 * ((L + 1) / 2 : ℕ) * L * ((T + ℓ - 1) / ℓ : ℕ) /
        (((L + 1) / 2 : ℕ) * (200 : ℝ)) := by gcongr
    _ = _ := by field_simp; ring

open Classical in
/-- Block-level bound. Only the reported blocks and the record are
observed, and every other mechanism is charged as an unflagged fault. -/
theorem blocks_le (hL : 2 ≤ L) (A : Ω → FaultAssignment L T)
    (M : Ω → Finset (Bool × Block L T ℓ)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (he : ∀ ω, Mechanism.Explains (blockFootprint ℓ) (A ω)
      (erasureSet (M ω) ∪ pauliSet (M ω)))
    {pE pP : ℝ} (he' : 0 ≤ pE) (hp : 0 ≤ pP)
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (erasurePauliRate pE pP))
    (hr : Real.exp 1 * 74 * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ ω with RecordFailure hL (A ω) (recover hL (erasureSet (M ω))), w ω ≤
      (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 100 *
        (Real.exp 1 * 74 * (pE + 2 * Real.sqrt pP)) ^ ((L + 1) / 2) /
        (1 - Real.exp 1 * 74 * (pE + 2 * Real.sqrt pP)) := by
  have hp' : pP ≤ 1 := by
    by_contra! ho
    have hs := Real.sqrt_lt_sqrt (by norm_num) ho
    rw [Real.sqrt_one] at hs
    nlinarith [Real.add_one_le_exp 1, mul_nonneg (Real.exp_pos 1).le he']
  have h := Mechanism.Flagged.failureMass_le hL (blockFootprint ℓ) A M w hw
    he he' hp hp' hn (by omega : 1 ≤ (L + 1) / 2) (block_distance hL ℓ)
    (block_degree_le hL) (by decide) (by simpa using hr)
  norm_num only [Nat.cast_ofNat] at h
  refine h.trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (prefactor hL T ℓ) (by positivity))
    (sub_nonneg.mpr hr.le)

open Classical in
/-- **Coarse leakage flags.** All labels on the affected hardware may
be adversarial. This bound does not require independent mechanisms. -/
theorem failure_le (hL : 2 ≤ L) (hℓ : 1 ≤ ℓ)
    (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (he : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    (hp : 0 ≤ p) (hl : 0 ≤ pL)
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (hr : ratio ℓ p pL < 1) :
    ∑ ω with RecordFailure hL (A ω) (recover hL (flags hℓ (M ω))), w ω ≤
      (L : ℝ) * ((T + ℓ - 1) / ℓ : ℕ) / 100 *
        ratio ℓ p pL ^ ((L + 1) / 2) / (1 - ratio ℓ p pL) := by
  exact blocks_le hL A (fun ω => marked hℓ (M ω)) w hw
    (fun ω => by rw [projections]; exact block_explains hℓ (he ω))
    (by positivity) (by positivity) (noise hℓ M w hp hl hn) hr

end Toric.Extraction.Leakage.Flags
