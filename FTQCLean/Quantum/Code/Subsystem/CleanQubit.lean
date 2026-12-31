/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.MajoritySize
import FTQCLean.Quantum.Code.Subsystem.UnitaryRecovery

/-!
# One clean auxiliary qubit for one logical qubit

At distance at least two a subsystem encoding of a qubit cannot fill the whole
Hilbert space. Conversely, for any prescribed distance d, one initialized qubit
suffices if the total width may grow. The remaining auxiliaries have arbitrary
joint state. The encoding and decoding unitaries have no locality constraint.

This answers question (i) in §6 of Klappenecker and Sarvepalli, *On Subsystem
Codes Beating the Hamming or Singleton Bound* (arXiv:quant-ph/0703213). The
question concerns arbitrary subsystem codes. Their Theorem 3.6 concerns linear
Clifford subsystem codes.
-/

open Matrix LinearCode
open scoped Kronecker

namespace Reliability

variable {ι A G : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- An isometry with subsystem distance at least two and nontrivial logical
system cannot fill the whole Hilbert space. -/
theorem SubsystemDistance.space [Fintype A] [DecidableEq A] [Nontrivial A]
    [Fintype G] [DecidableEq G] [Nonempty G] {W : Matrix (ι → F2) (A × G) ℂ}
    (h : SubsystemDistance W d) (hd : 1 < d) :
    Fintype.card (A × G) < Fintype.card (ι → F2) := by
  have hw : W.IsIsometry := h.1
  refine lt_of_le_of_ne (hw.card_le W) fun he ↦ ?_
  have hfull : W * Wᴴ = 1 := (hw.isUnitaryBetween_of_card_eq W he.symm).2
  have hall (t : ℕ) {E : Matrix (ι → F2) (ι → F2) ℂ}
      (hE : E ∈ siteErrors (fun _ : ι ↦ F2) t) :
      ∃ B : Matrix G G ℂ, Wᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ B := by
    induction t generalizing E with
    | zero => exact h.detects (by omega : 0 < d) hE
    | succ t ih =>
      refine rectangular_span W W ?_ (siteErrors_add_le_span_mul t 1 hE)
      rintro _ ⟨P, hp, Q, hq, rfl⟩
      obtain ⟨B, hB⟩ := ih (conjTranspose_mem_siteErrors hp)
      obtain ⟨C, hC⟩ := h.detects hd hq
      refine ⟨B * C, ?_⟩
      calc
        _ = Wᴴ * Pᴴ * (W * Wᴴ) * Q * W := by
          rw [hfull, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Wᴴ * Pᴴ * W) * (Wᴴ * Q * W) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hB, hC, ← mul_kronecker_mul, Matrix.one_mul]
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨g⟩ := ‹Nonempty G›
  let L : Matrix (A × G) (A × G) ℂ := Matrix.single (a, g) (b, g) 1
  have hL : W * L * Wᴴ ∈ siteErrors (fun _ : ι ↦ F2) (Fintype.card ι) := by
    rw [siteErrors_eq_top le_rfl]
    exact Submodule.mem_top
  obtain ⟨B, hB⟩ := hall _ hL
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.1, Matrix.one_mul, Matrix.mul_assoc,
    h.1, Matrix.mul_one] at hB
  have := congrArg (fun M : Matrix (A × G) (A × G) ℂ ↦ M (a, g) (b, g)) hB
  simp [L, hab] at this

namespace Majority

/-- The basis of the unconstrained auxiliary register. -/
abbrev Rest (ι : Type) [Fintype ι] := Fin (Fintype.card ι - 2) → F2

/-- Put the only clean qubit in state zero. -/
def start (ι : Type) [Fintype ι] : Rest ι ↪ F2 × Rest ι where
  toFun g := (0, g)
  inj' _ _ h := congrArg Prod.snd h

/-- An operational form of the construction. On the input with only the first
ancilla initialized, U encodes with the claimed distance. For every error in
the entire t-site span its adjoint returns the input on the logical system. -/
theorem OneClean.unitary (h : OneClean ι d) (hι : 2 ≤ Fintype.card ι)
    {t : ℕ} (ht : 2 * t < d) :
    ∃ U : Matrix (ι → F2) (F2 × F2 × Rest ι) ℂ, U.IsUnitaryBetween ∧
      let W := U * ((1 : Matrix F2 F2 ℂ) ⊗ₖ basisInclusion (start ι))
      SubsystemDistance W d ∧
      ∀ E ∈ siteErrors (fun _ : ι ↦ F2) t, ∃ B : Matrix (F2 × Rest ι) (Rest ι) ℂ,
        Uᴴ * E * W = (1 : Matrix F2 F2 ℂ) ⊗ₖ B := by
  have hc : Fintype.card (ι → F2) = Fintype.card (F2 × F2 × Rest ι) := by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [← mul_assoc, show (2 : ℕ) * 2 = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le hι]
  obtain ⟨W, hW⟩ := h
  obtain ⟨U, hU, rfl, hE⟩ := hW.inverse ht (start ι) hc
  exact ⟨U, hU, hW, hE⟩

/-- For every positive distance, a unitary on precisely 256 d⁴ physical
qubits meets the subsystem condition with a single initialized auxiliary qubit
and corrects the span of errors of weight at most ⌊(d−1)/2⌋ by its adjoint. -/
theorem arbitrary_distance (hd : 0 < d) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I = 256 * d ^ 4 ∧
      ∃ U : Matrix (I → F2) (F2 × F2 × Rest I) ℂ, U.IsUnitaryBetween ∧
        let W := U * ((1 : Matrix F2 F2 ℂ) ⊗ₖ basisInclusion (start I))
        SubsystemDistance W d ∧
        ∀ E ∈ siteErrors (fun _ : I ↦ F2) ((d - 1) / 2), ∃ B : Matrix (F2 × Rest I) (Rest I) ℂ,
          Uᴴ * E * W = (1 : Matrix F2 F2 ℂ) ⊗ₖ B := by
  let i := 16 * d ^ 2 - 1
  let I := Sites (Fin i)
  have he : i + 1 = 16 * d ^ 2 := by
    unfold i
    have : 0 < 16 * d ^ 2 := by positivity
    omega
  have hc : Fintype.card I = 256 * d ^ 4 := by
    simp only [I, Sites, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, he]
    ring
  have hp : 0 < d ^ 4 := by positivity
  have hI : 2 ≤ Fintype.card I := by omega
  exact ⟨I, inferInstance, inferInstance, hc,
    (oneClean (i := i) hd he.ge).unitary hI (by omega)⟩

/-- Question (i) in §6 of Klappenecker and Sarvepalli has a negative answer
already for one logical qubit at distance two. -/
theorem singleton_fails :
    ¬ ∀ (I : Type) [Fintype I] [DecidableEq I] (r d : ℕ)
      (W : Matrix (I → F2) (F2 × (Fin r → F2)) ℂ), SubsystemDistance W d →
        1 + r + 2 * d ≤ Fintype.card I + 2 := by
  intro h
  obtain ⟨W, hW⟩ := example64
  have hk := h (Sites (Fin 7)) _ 2 W hW
  simp [Sites] at hk

end Majority
end Reliability
