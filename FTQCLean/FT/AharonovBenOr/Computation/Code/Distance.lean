/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.GateSpread
import FTQCLean.FT.GeneralCode.Gadgets
import FTQCLean.Quantum.Channel.Correction
import FTQCLean.Quantum.Code.Distance

/-!
# The distance of a computation code

A code with a recovery circuit that corrects `q` sites is a quantum error-correcting code in the
sense of the rest of the library (`IsQECCWith`, `QCode.IdealDecoder`), and its distance is at least
`2q + 1` (`Definition20.distGE`). If the letter of a word can be read on `m` sites then the
distance is at most `m`, so `2q < m` (`Corrects.two_mul_lt`).
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q S : Ports} {G : Alphabet Q} {q ℓ : ℕ}

/-- The encoded states, as a subspace. -/
def Code.space (c : Code Q S) : QCode (S → Q) := LinearMap.range c.embed.mulVecLin

section

variable {c : Code Q S} {v : Script G S S}

/-- Recovery followed by the inverse of the encoding decodes all errors on `q` sites. -/
theorem Corrects.isQECCWith [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v) :
    IsQECCWith c.embed (logical c v) (ManyBody.weightAtMostOperators (fun _ : S => Q) q : Set (Act Q
        S S)) := by
  rw [ManyBody.weightAtMostOperators_eq_span, isQECCWith_span_iff,
      isQECCWith_iff_forall_exists_scalar]
  refine ⟨hr.logical_tp, fun N hN i => ?_⟩
  rw [Matrix.mul_assoc]
  exact hc.logical_reads le_rfl i _ (supported_sector c hN (isSupportedOn_opSupport N))

/-- The code as a code with an ideal decoder for `q` errors, the data of the fault-tolerance
properties for a general code in `FT/GeneralCode/Gadgets` (Gottesman, Section 10.2). -/
def Corrects.idealDecoder [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v) :
    c.space.IdealDecoder q (Wire one Q) where
  enc := ⟨c.embed, c.gram, rfl⟩
  dec := logical c v
  isQECCWith := hc.isQECCWith hr

/-- A code that corrects `q` sites has distance at least `2q + 1`. -/
theorem Corrects.distGE [Nonempty Q] (hc : Corrects c q v) : c.space.DistGE (2 * q + 1) := by
  rw [QCode.distGE_iff_corrects_siteErrors, ManyBody.weightAtMostOperators_eq_span,
      QCode.corrects_span_iff, Code.space,
    QCode.corrects_range_iff c.gram]
  have h (E : Act Q S S) (hE : E.opWeight ≤ q) (i : v.ideal.Index) :
      ∃ z : ℂ, v.ideal.op i * E * c.embed = z • c.embed := by
    rw [Matrix.mul_assoc]
    exact hc.restored le_rfl (ideal_branch v i) (supported_sector c hE (isSupportedOn_opSupport E))
  intro E hE F hF
  choose a ha using h E hE
  choose b hb using h F hF
  refine ⟨∑ i, star (a i) * b i, ?_⟩
  rw [KrausFamily.IsTP.conjTranspose_mul_mul_eq_sum v.ideal_tp, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, hb, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, c.gram, smul_smul]

/-- If the letter `g x` of every word `x` in the support of the code can be read on the sites `s`,
then the distance is at most the number of these sites. -/
theorem Code.not_distGE [Nontrivial Q] (c : Code Q S) {s : Finset S} (g : Wire S Q → Q)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y)
    (hc : ∀ x a, c.embed x a ≠ 0 → g x = a ()) : ¬ c.space.DistGE (s.card + 1) := by
  classical
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  let D : Act Q S S := Matrix.diagonal fun x => if g x = a then 1 else 0
  have hD : D ∈ ManyBody.supportedOperators (fun _ : S => Q) s :=
    ManyBody.diagonal_mem_supportedOperators fun x y hxy => by rw [hg x y hxy]
  obtain ⟨z, hz⟩ := (QCode.mem_detectable_range_iff c.gram).mp (h s (Nat.lt_succ_self _) hD)
  have he : D * c.embed =
      c.embed * Matrix.diagonal fun y : Wire one Q => if y () = a then (1 : ℂ) else 0 := by
    ext x y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h₀ : c.embed x y = 0
    · rw [h₀, mul_zero, zero_mul]
    rw [hc x y h₀, mul_comm]
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, c.gram, Matrix.one_mul] at hz
  have h₁ := congrFun (congrFun hz fun _ => a) fun _ => a
  have h₂ := congrFun (congrFun hz fun _ => b) fun _ => b
  rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq] at h₁ h₂
  rw [← h₁, ite_eq_left rfl, ite_eq_right hab.symm] at h₂
  exact zero_ne_one h₂

/-- If the letter of every word in the support of the code can be read on the sites `s`, then a
circuit corrects fewer than `s.card / 2` sites. -/
theorem Corrects.two_mul_lt [Nontrivial Q] (h : Corrects c q v) {s : Finset S} (g : Wire S Q → Q)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y)
    (hc : ∀ x a, c.embed x a ≠ 0 → g x = a ()) : 2 * q < s.card := by
  by_contra hn
  exact c.not_distGE g hg hc (h.distGE.mono (by omega))

end

variable {W : Target.SetUp Q}

/-- A computation code for `q` errors has distance at least `2q + 1`. -/
theorem Definition20.distGE (c : Definition20 G W S q ℓ) : c.code.space.DistGE (2 * q + 1) :=
  let _ : Nonempty Q := ⟨W.blank⟩
  c.corrects.distGE

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
