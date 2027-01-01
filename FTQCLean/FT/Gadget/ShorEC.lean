/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Decoding.CSSCorrection
import FTQCLean.Stabilizer.Distance
import FTQCLean.Stabilizer.Frame

/-!
# Shor error correction for one fault

Shor's error-correction gadget measures the syndrome of a stabilizer code with cat states,
one generator at a time, and repeats the whole syndrome measurement. The cat-state measurement
of a single generator is analysed in `FTQCLean.FT.Gadget.PauliMeasurement`: one fault in it changes
the reported outcome and applies at most one single-qubit error to the data. This file treats
the gadget at the level of Pauli errors, which is where the notes verify the conditions EC-A
and EC-B for `t = 1`.

**The model.** A run of `m` rounds (`FT.ShorEC.Run`) records the Pauli error `err i` on the data
before round `i`, the syndrome `syn i` reported by round `i`, and the set of faulty rounds. A
fault-free round reports the syndrome of the current error and leaves it unchanged; a faulty
round reports an arbitrary syndrome and multiplies the error by a Pauli operator of weight at
most one. With `m = 4` rounds the gadget uses the first pair of consecutive rounds that agree,
and applies the entry of the correction table for their syndrome (`FT.ShorEC.Run.usedSyn`,
`FT.ShorEC.Run.out`).

**The results.** For one fault among `(t + 1) ^ 2` rounds some `t + 1` consecutive rounds are
fault-free (`FT.ShorEC.exists_block_notMem`), so for `t = 1` two consecutive rounds agree on the
true syndrome. With at most one fault the output differs from an element of the normalizer, that
is from a code state, by at most as many single-qubit errors as there were faults, whatever the
input (`FT.ShorEC.Run.ecA`, EC-A). If moreover the input error and the faults together are at most
one, the output is a code state with at most one error and the same logical state as the input
(`FT.ShorEC.Run.ecB`, `FT.ShorEC.Run.exists_toMatrix_out_mulVec_eq`, EC-B), so that the ideal
decoder returns the input.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (repetition of the syndrome
measurement, "two consecutive syndromes must agree", and the verification of propagation and
correctness for `t = 1`).

## Main definitions

* `FT.ShorEC.Run`: a run of repeated syndrome measurements.
* `FT.ShorEC.Run.usedSyn`, `FT.ShorEC.Run.out`: the repetition rule and the output error.

## Main statements

* `FT.ShorEC.exists_block_notMem`: `t + 1` consecutive fault-free rounds among `(t + 1) ^ 2`.
* `FT.ShorEC.Run.usedSyn_eq`: the syndrome used is the true syndrome of the input or output
  error.
* `FT.ShorEC.Run.ecA`, `FT.ShorEC.Run.ecB`, `FT.ShorEC.Run.exists_toMatrix_out_mulVec_eq`.
-/

open Finset Pauli Matrix

namespace FT.ShorEC

/-- **The repetition rule for `t` faults** (Trivedi, NAT3045 (2026), Part 3, §2.2: "in general
`(t + 1)^2` repetitions"): if at most `t` of `(t + 1) ^ 2` rounds are faulty, some block of
`t + 1` consecutive rounds `j (t + 1), …, j (t + 1) + t` is fault-free. -/
theorem exists_block_notMem (t : ℕ) (Φ : Finset ℕ) (hΦ : #Φ ≤ t) :
    ∃ j < t + 1, ∀ k, j * (t + 1) ≤ k → k < (j + 1) * (t + 1) → k ∉ Φ := by
  have hcard : #(Φ.image (· / (t + 1))) < #(range (t + 1)) := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (Nat.lt_succ_of_le hΦ)
  obtain ⟨j, hj, hjn⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨j, mem_range.mp hj, fun k hk1 hk2 hk => hjn (mem_image.mpr ⟨k, hk, ?_⟩)⟩
  have h0 : 0 < t + 1 := Nat.succ_pos t
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h0).mpr hk2))
    ((Nat.le_div_iff_mul_le h0).mpr hk1)

variable {ι lam κ : Type*} [Fintype ι] [Fintype lam] [Fintype κ]
  {S : StabCode ι}

/-- A run of `m` rounds of syndrome measurement on the data (Trivedi, NAT3045 (2026), Part 3,
§2.2): the error `err i` before round `i`, the reported syndromes `syn i`, and the faulty rounds.
A fault-free round reports the syndrome of the current error and does not change it; a faulty
round reports an arbitrary syndrome and applies an error of weight at most one, as a single fault
in the cat-state measurement does. -/
structure Run (F : S.Frame lam κ) (m : ℕ) where
  /-- The error on the data before round `i`; `err 0` is the input error. -/
  err : ℕ → Pauli ι
  /-- The syndrome reported by round `i`. -/
  syn : ℕ → κ → F2
  /-- The faulty rounds. -/
  faulty : Finset ℕ
  faulty_lt : ∀ i ∈ faulty, i < m
  /-- A fault-free round. -/
  good : ∀ i < m, i ∉ faulty → err (i + 1) = err i ∧ syn i = F.syndrome (err i)
  /-- A faulty round. -/
  bad : ∀ i ∈ faulty, ∃ G : Pauli ι, G.weight ≤ 1 ∧ err (i + 1) = G * err i

namespace Run

variable {F : S.Frame lam κ} {m : ℕ} (R : Run F m)

omit [Fintype κ] in
theorem err_add_eq (a : ℕ) :
    ∀ n, a + n ≤ m → (∀ k, a ≤ k → k < a + n → k ∉ R.faulty) → R.err (a + n) = R.err a := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro hm hk
    rw [← add_assoc, (R.good (a + n) (by omega) (hk _ (by omega) (by omega))).1]
    exact ih (by omega) fun k h1 h2 => hk k h1 (by omega)

omit [Fintype κ] in
/-- With at most one fault, the output error is the input error times an error of weight at
most the number of faults, and every intermediate error is the input or the output error. -/
theorem exists_err (hR : #R.faulty ≤ 1) :
    (∃ G : Pauli ι, G.weight ≤ #R.faulty ∧ R.err m = G * R.err 0) ∧
      ∀ k ≤ m, R.err k = R.err 0 ∨ R.err k = R.err m := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with h0 | h1
  · have hnone : ∀ k, k ∉ R.faulty := fun k hk => by simp_all
    have hall : ∀ k ≤ m, R.err k = R.err 0 := fun k hk => by
      simpa using R.err_add_eq 0 k (by omega) fun j _ _ => hnone j
    exact ⟨⟨1, by simp, by simp [hall m le_rfl]⟩, fun k hk => Or.inl (hall k hk)⟩
  · obtain ⟨f, hf⟩ := card_eq_one.mp h1
    have hfm : f < m := R.faulty_lt f (by simp [hf])
    obtain ⟨G, hG, hGe⟩ := R.bad f (by simp [hf])
    have hbefore : ∀ k ≤ f, R.err k = R.err 0 := fun k hk => by
      simpa using R.err_add_eq 0 k (by omega) fun j _ hj => by simp [hf]; omega
    have hafter : ∀ k, f + 1 ≤ k → k ≤ m → R.err k = R.err (f + 1) := fun k hk1 hk2 => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk1
      exact R.err_add_eq (f + 1) n hk2 fun j hj _ => by simp [hf]; omega
    have hm : R.err m = G * R.err 0 := by
      rw [hafter m (by omega) le_rfl, hGe, hbefore f le_rfl]
    refine ⟨⟨G, by rw [h1]; exact hG, hm⟩, fun k hk => ?_⟩
    by_cases hkf : k ≤ f
    · exact Or.inl (hbefore k hkf)
    · exact Or.inr ((hafter k (by omega) hk).trans (hafter m (by omega) le_rfl).symm)

/-- The repetition rule for `t = 1` with four rounds: the syndrome of the first pair of
consecutive rounds that agree (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
def usedSyn (R : Run F 4) : κ → F2 :=
  if R.syn 0 = R.syn 1 then R.syn 1 else if R.syn 1 = R.syn 2 then R.syn 2 else R.syn 3

/-- The error on the data after the correction `dec (usedSyn)` of the table. -/
def out (R : Run F 4) : Pauli ι := F.dec R.usedSyn * R.err 4

/-- **The syndrome used is a true syndrome**: with at most one fault, it is the syndrome of the
input error or of the error after the last round. -/
theorem usedSyn_eq (R : Run F 4) (hR : #R.faulty ≤ 1) :
    R.usedSyn = F.syndrome (R.err 0) ∨ R.usedSyn = F.syndrome (R.err 4) := by
  obtain ⟨-, herr⟩ := R.exists_err hR
  have hok : ∀ i < 4, i ∉ R.faulty →
      R.syn i = F.syndrome (R.err 0) ∨ R.syn i = F.syndrome (R.err 4) := fun i hi hf => by
    rw [(R.good i hi hf).2]
    rcases herr i hi.le with h | h <;> simp [h]
  have hone : ∀ i j, i ≠ j → i ∉ R.faulty ∨ j ∉ R.faulty := fun i j hij => by
    by_contra h
    push Not at h
    exact absurd (card_le_one.mp hR i h.1 j h.2) hij
  unfold usedSyn
  split_ifs with h01 h12
  · rcases hone 0 1 (by decide) with h | h
    · exact h01 ▸ hok 0 (by decide) h
    · exact hok 1 (by decide) h
  · rcases hone 1 2 (by decide) with h | h
    · exact h12 ▸ hok 1 (by decide) h
    · exact hok 2 (by decide) h
  · by_cases h3 : 3 ∈ R.faulty
    · exfalso
      have h0 : 0 ∉ R.faulty := (hone 0 3 (by decide)).resolve_right (by simpa using h3)
      have h1 : 1 ∉ R.faulty := (hone 1 3 (by decide)).resolve_right (by simpa using h3)
      have e0 := R.good 0 (by decide) h0
      exact h01 (by rw [e0.2, (R.good 1 (by decide) h1).2, e0.1])
    · exact hok 3 (by decide) h3

/-- **EC-A for Shor error correction, `t = 1`** (Trivedi, NAT3045 (2026), Part 3, §2.2,
"verifying propagation"): with at most one fault and an input error of any weight, the output
error is an element of the normalizer (which maps the code to itself) followed by an error of
weight at most the number of faults. -/
theorem ecA (R : Run F 4) (hR : #R.faulty ≤ 1) :
    ∃ G N : Pauli ι, R.out = G * N ∧ G.weight ≤ #R.faulty ∧ N ∈ S.normalizer := by
  obtain ⟨⟨G, hG, hGe⟩, -⟩ := R.exists_err hR
  have hgen := F.isBasis.isGeneratedBy
  rcases R.usedSyn_eq hR with h | h
  · refine ⟨G, G⁻¹ * R.out, by group, hG, hgen.syndrome_eq_zero_iff.mp ?_⟩
    simp only [out, h, hGe, syndrome_mul, syndrome_inv, StabCode.Frame.syndrome, F.syndrome_dec]
    funext k
    simp only [Pi.add_apply, Pi.zero_apply]
    abel_nf
    simp [CharTwo.two_eq_zero]
  · refine ⟨1, R.out, by simp, by simp, hgen.syndrome_eq_zero_iff.mp ?_⟩
    simp only [out, h, syndrome_mul, StabCode.Frame.syndrome, F.syndrome_dec]
    exact F2.vec_add_self _

/-- **EC-B for Shor error correction, `t = 1`, at the level of Pauli errors** (Trivedi,
NAT3045 (2026), Part 3, §2.2, "verifying correctness"): for a table of least weight, if the
input error and the number of faults add up to at most one, the output error is an element of
the normalizer of weight at most two followed by an error of weight at most one. -/
theorem ecB (R : Run F 4) (hmin : F.IsMinWeight) (hR : (R.err 0).weight + #R.faulty ≤ 1) :
    ∃ G N : Pauli ι, R.out = G * N ∧ G.weight ≤ 1 ∧ N ∈ S.normalizer ∧ N.weight ≤ 2 := by
  obtain ⟨⟨G, hG, hGe⟩, -⟩ := R.exists_err (by omega)
  have hgen := F.isBasis.isGeneratedBy
  rcases R.usedSyn_eq (by omega) with h | h
  · refine ⟨G, G⁻¹ * R.out, by group, by omega, hgen.syndrome_eq_zero_iff.mp ?_, ?_⟩
    · simp only [out, h, hGe, syndrome_mul, syndrome_inv, StabCode.Frame.syndrome, F.syndrome_dec]
      funext k
      simp only [Pi.add_apply, Pi.zero_apply]
      abel_nf
      simp [CharTwo.two_eq_zero]
    · have h1 := GenPauli.weight_mul_le G⁻¹ R.out
      have h2 := GenPauli.weight_mul_le (F.dec (F.syndrome (R.err 0))) (G * R.err 0)
      have h3 := GenPauli.weight_mul_le G (R.err 0)
      have h4 := hmin (R.err 0)
      rw [GenPauli.weight_inv] at h1
      simp only [out, h, hGe] at h1 ⊢
      omega
  · refine ⟨1, R.out, by simp, by simp, hgen.syndrome_eq_zero_iff.mp ?_, ?_⟩
    · simp only [out, h, syndrome_mul, StabCode.Frame.syndrome, F.syndrome_dec]
      exact F2.vec_add_self _
    · have h2 := GenPauli.weight_mul_le (F.dec (F.syndrome (R.err 4))) (R.err 4)
      have h3 := GenPauli.weight_mul_le G (R.err 0)
      have h4 := hmin (R.err 4)
      simp only [out, h]
      rw [hGe] at h2 h4 ⊢
      omega

/-- **EC-B for Shor error correction, `t = 1`** (Trivedi, NAT3045 (2026), Part 3, §2.2,
"verifying correctness"): for a code of distance at least three with a table of least weight, if
the input error and the faults add up to at most one, the output on a code state `ψ` is, up to a
phase, `G ψ` with `G` of weight at most one: a correctable error on the same code state, which
the ideal decoder maps to `ψ`. -/
theorem exists_toMatrix_out_mulVec_eq [DecidableEq ι] (R : Run F 4) (hmin : F.IsMinWeight)
    (hd : S.DistGE 3) (hR : (R.err 0).weight + #R.faulty ≤ 1) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.codeSpace) :
    ∃ (G : Pauli ι) (k : ZMod 4), G.weight ≤ 1 ∧
      toMatrix R.out *ᵥ ψ = Complex.I ^ k.val • (toMatrix G *ᵥ ψ) := by
  obtain ⟨G, N, hout, hG, hN, hNw⟩ := R.ecB hmin hR
  obtain ⟨k, hk⟩ := StabCode.exists_toMatrix_mulVec_eq_of_toSymp_mem_hat
    (hd N hN (by omega)) hψ
  refine ⟨G, k, hG, ?_⟩
  rw [hout, map_mul, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_smul]

end Run

end FT.ShorEC
