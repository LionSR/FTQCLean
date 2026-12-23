/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.KrausMap.KrausFamilyProd
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumSector

/-!
# Entangled output of the physical X-noise circuit

A column-independent multiplier on each Kraus operator implies exact
channel equality after summing the full environment. This proof includes
the arbitrary spectator on both sides, with no classical final readout.
-/

open scoped Kronecker

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

theorem channel_of_proportional (x : X) (K : KrausFamily X X) (P : Matrix X X ℂ)
    (ht : K.IsTP) (hu : (KrausFamily.single P).IsTP) (hp : ∀ i, ∃ c : ℂ, K.op i = c • P)
    (ρ : Matrix (X × E) (X × E) ℂ) :
    (K.tensorRight E).map ρ = ((KrausFamily.single P).tensorRight E).map ρ := by
  choose c hc using hp
  have he : Pᴴ * P = 1 := by
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at hu
  have norm : ∑ j, c j * star (c j) = 1 := by
    have hh := congrArg (fun M : Matrix X X ℂ => M x x)
      (show ∑ j, (K.op j)ᴴ * K.op j = 1 from ht)
    simp only [Matrix.sum_apply, hc, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hh
    exact hh
  let Q := P ⊗ₖ (1 : Matrix E E ℂ)
  change (∑ j : K.Index × Unit,
      (K.op j.1 ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (K.op j.1 ⊗ₖ (1 : Matrix E E ℂ))ᴴ) =
    ∑ _ : Unit × Unit, Q * ρ * Qᴴ
  have norm' : ∑ j, star (c j) * c j = 1 := by
    rw [← norm]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, hc, Matrix.smul_kronecker,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.sum_smul]
  rw [norm', one_smul]

variable {n m t r k : ℕ}

def transfer (hm : 0 < m) (p : Program n m t) (F : Fin t → Marks n m r)
    (d : Fin t → Rack n m r) : KrausFamily (Data n m) (Data n m) :=
  transmit hm (execute p F (fun a => plant (d a))).channel

theorem transfer_tp (hm : 0 < m) (p : Program n m t) (F : Fin t → Marks n m r)
    (d : Fin t → Rack n m r) : (transfer hm p F d).IsTP :=
  transmit_tp _ (execute _ _ _).tp

theorem transfer_exact (hm : 4 * k < m) {p : Program n m t} (hp : Reversible p)
    (F : Fin t → Marks n m r) (d : Fin t → Rack n m r)
    (hf : ∀ a i, Labels.Sparse k (F a i)) (ρ : Matrix (Data n m × E) (Data n m × E) ℂ) :
    ((transfer (by omega) p F d).tensorRight E).map ρ = ((logical p).tensorRight E).map ρ :=
  channel_of_proportional (fun _ => false) _ _ (transfer_tp _ _ _ _)
    (logical_tp p hp) (proportional hm hp F d hf) ρ

end

end FTQCLean.AharonovBenOr.Repetition.Quantum
