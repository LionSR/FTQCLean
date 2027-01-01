/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Memory
import FTQCLean.FT.Surface.Factory.Source.Hold

/-!
# A final unobserved data fault obstructs exact recovery

The terminal syndrome and correction are the ideal boundary of the proved
instrument. For every distance at least two, one additional X after that
boundary takes a positive-mass clean output out of the code. Thus a model
allowing that extra location cannot keep the same exact good-branch law
and the same failure predicate. A noisy boundary needs a new invariant or
a charged failure.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register
open LatticeSurgery.Seam.Parallel.Register.Factory
open LatticeSurgery.Seam.Time

namespace MemoryDraw

variable {m T : ℕ}

theorem decoder_zero {C D I : Type} [Fintype C] [Fintype D] [Fintype I]
    (P : DistProblem C D I) : P.minWeightDecoder.decode 0 = 0 := by
  have h := P.isMinWeight_minWeightDecoder.2 0 0 rfl
  rw [Matrix.mulVec_zero, hammingNorm_zero] at h
  exact hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero h)

theorem stream_zero {n : ℕ} {Q L O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {D : DistProblem (Fin n × Q) O V} (B : Frontier.Port D L) : B.decoder.decode 0 = 0 := by
  have h := B.minimum.2 0 0 rfl
  rw [Matrix.mulVec_zero, hammingNorm_zero] at h
  exact hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero h)

theorem clean_good (m T : ℕ) : ¬ (induced (0 : MemoryDraw m T)).Fails := by
  have h (v) : ((pairRound m).series T).values 0 v = 0 :=
    ((pairRound m).series T).vanishes 0 v (fun _ _ _ => rfl)
  have x : (pairRound m).xHistory (0 : MemoryDraw m T) = 0 :=
    funext fun _ => congrArg Prod.fst (h _)
  have z : (pairRound m).zHistory (0 : MemoryDraw m T) = 0 :=
    funext fun _ => congrArg Prod.snd (h _)
  simp [Fault.Fails, induced, F2.indicator_support, x, z, MemFails, MemZFails, stream_zero]

/-- The recovered state on a clean tape is a scalar multiple of the input.
No normalization or restriction to a preferred syndrome record is used. -/
theorem clean_law (r : Tape m T) :
    ∃ c : ℂ, ∀ ψ ∈ (incoming m).codeSpace, circuit 0 r *ᵥ ψ = c • ψ := by
  obtain ⟨e, h⟩ := represents (0 : MemoryDraw m T)
  obtain ⟨a, g⟩ := (induced (0 : MemoryDraw m T)).step.law r (clean_good m T) trivial
  refine ⟨F2.sign ℂ e * a, fun ψ enc => ?_⟩
  have k := g ψ enc
  change _ = a • ((1 : Matrix (Early.Word m) (Early.Word m) ℂ) *ᵥ ψ) at k
  rw [h, Matrix.smul_mulVec, k, Matrix.one_mulVec, smul_smul]

def corner (m : ℕ) : Patches m := .inl (.inl (0, 0))

theorem corner_detected (a : ℕ) :
    Early.oldWord (Pi.single (corner (a + 1)) 1) ≠ 0 := by
  rw [← capH_mulVec]
  intro h
  have k : capH (a + 1) (.inl (0, 0)) ⬝ᵥ Pi.single (corner (a + 1)) 1 = 0 :=
    congrFun h (.inl (0, 0))
  rw [dotProduct_single, mul_one] at k
  simp [corner, capH, openRepCheck] at k

theorem zero_syndrome {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    synProj 0 *ᵥ ψ = ψ := by
  have h := synProj_shift enc 0 0
  rw [← capH_mulVec, Matrix.mulVec_zero, ite_eq_left rfl, shift_zero', Matrix.one_mulVec] at h
  exact h

theorem shift_outside {e : Early.Word m} (detected : Early.oldWord e ≠ 0)
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) (live : ψ ≠ 0) :
    shift e *ᵥ ψ ∉ (incoming m).codeSpace := by
  intro k
  have z : shift e *ᵥ ψ = 0 := by
    rw [← zero_syndrome k, synProj_shift enc, ite_eq_right detected]
  apply live
  have hz := congrArg (fun v => shift e *ᵥ v) z
  simpa only [Matrix.mulVec_mulVec, LatticeSurgery.Seam.Time.shift_mul_shift, F2.vec_add_self,
      shift_zero',
    Matrix.one_mulVec, Matrix.mulVec_zero] using hz

theorem final_X_outside (a : ℕ) {ψ : Early.Word (a + 1) → ℂ}
    (enc : ψ ∈ (incoming (a + 1)).codeSpace) (live : ψ ≠ 0) :
    shift (Pi.single (corner (a + 1)) 1) *ᵥ ψ ∉ (incoming (a + 1)).codeSpace :=
  shift_outside (corner_detected a) enc live

theorem terminal_obstruction (a T : ℕ) :
    ∃ (ψ : Early.Word (a + 1) → ℂ) (r : Tape (a + 1) T),
      ψ ∈ (incoming (a + 1)).codeSpace ∧ mass ψ = 1 ∧
      0 < mass (circuit 0 r *ᵥ ψ) ∧
      (shift (Pi.single (corner (a + 1)) 1) * circuit 0 r) *ᵥ ψ ∉
        (incoming (a + 1)).codeSpace := by
  let p := resetZero (a + 1)
  let ψ := Hold.initial p
  have enc := Hold.initial_mem p
  have unit : mass ψ = 1 := Hold.initial_unit p
  have live : ∃ r : Tape (a + 1) T, 0 < mass (circuit 0 r *ᵥ ψ) := by
    by_contra! h
    have w := mass_tp (complete (0 : MemoryDraw (a + 1) T)) ψ
    rw [unit] at w
    have b : ∑ r : Tape (a + 1) T, mass (circuit 0 r *ᵥ ψ) ≤ 0 :=
      sum_nonpos fun r _ => h r
    rw [w] at b
    exact one_pos.not_ge b
  obtain ⟨r, hr⟩ := live
  obtain ⟨c, hc⟩ := clean_law r
  refine ⟨ψ, r, enc, unit, hr, ?_⟩
  rw [← Matrix.mulVec_mulVec]
  apply final_X_outside
  · rw [hc ψ enc]
    exact Submodule.smul_mem _ _ enc
  · exact fun e => hr.ne' ((mass_eq_zero_iff _).mpr e)

end MemoryDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction
