/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Lift

/-!
# One finite program for an entire finite algebraic instruction set

The only input fields are an instruction index and unary precision.
The address book is fixed before the catalogue of targets.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

open BitTime Turing

variable {l : ℕ}

def AlgebraicSet (S : Set Un) := ∀ U ∈ S, Algebraic U.val

theorem Addresses.generate [Nonempty E] (ha : Addresses S e g A on)
    {V : Fin l → Matrix.unitaryGroup E ℂ}
    (hs : AlgebraicSet S) (hv : ∀ i, Algebraic (V i).val) (q : Data (Fin m) d) :
    ∃ t : Fin l → ℕ → Tape m d, Fast₂ (index l) unary (tape m d) t ∧
      ∀ i k, (t i k).1 = k ∧ ValidFor q e g (V i) (t i k) := by
  choose U μ hμ he hu using fun i => lift_fixed (V := V i) e (hv i)
  let t i := describe q g (U i)
  have h : Fast unary (array l (tape m d)) (fun k i => t i k) :=
    Fast.array fun i => describe_fast (U := U i) (g := g) q (ha.algebraic hs) (hu i)
  exact ⟨t, (Fast₂.apply _ _).comp (h.comp Fast.snd) Fast.fst,
    fun i k => ⟨rfl, U i, μ i, hμ i, he i, describe_valid q g (U i) k⟩⟩

def requestCode (l : ℕ) := both (index l) unary

theorem requestCode_inj (l : ℕ) : Function.Injective (requestCode l) :=
  both_inj (fun _ _ h => Fin.ext (unary_inj h)) unary_inj

theorem query_bound (l : ℕ) : Bound Prod.snd (length (requestCode l)) := by
  apply (Bound.affine _ 1 (2 * l + 1)).mono
  rintro ⟨i, k⟩
  simp only [length, requestCode, both, pair_length, index, unary_length]
  omega

theorem Addresses.run [Nonempty E] (ha : Addresses S e g A on)
    {V : Fin l → Matrix.unitaryGroup E ℂ}
    (hq : Ready q g) (hs : AlgebraicSet S) (hv : ∀ i, Algebraic (V i).val) :
    ∃ (t : Fin l → ℕ → Tape m d) (M : BitTime.Block) (p : Polynomial ℕ),
      Fast₂ (index l) unary (tape m d) t ∧
      Fast₂ (index l) unary (word m) (fun i k => emit q on (t i k)) ∧
      ∀ i k, (t i k).1 = k ∧ ValidFor q e g (V i) (t i k) ∧
        Nonempty (TM2OutputsInTime M.bundle (requestCode l (i, k))
          (some (word m (emit q on (t i k)))) (p.eval k)) := by
  obtain ⟨t, ht, hv⟩ := ha.generate (V := V) hs hv q
  have h := (emit_fast hq.offset.pos on).comp ht
  obtain ⟨M, p, hp⟩ := h.budget (query_bound l)
  exact ⟨t, M, p, ht, h, fun i k => ⟨(hv i k).1, (hv i k).2, hp (i, k)⟩⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
