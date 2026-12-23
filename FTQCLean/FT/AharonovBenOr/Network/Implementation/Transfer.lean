/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Contract
import FTQCLean.FT.AharonovBenOr.Network.Response.CoherentThreshold

/-!
# Constant-accuracy synthesis of the final physical library

An implementation close to an intended channel can be treated as a
single effective location. This argument uses neither an inverse of
the intended gate nor a probability for any signed perturbation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
namespace Net

variable [Fintype O] [DecidableEq O]

def Reliable (u : Net G J A B) (read : Wire B Q → O) (p : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q → ∀ d : Hardware G J, d.Close η →
    IsProbDist (u.noisy d 1 read) ∧ statDist (u.noisy d 1 read) p ≤ ε

theorem Reliable.post {u : Net G J A B} {read : Wire B Q → O} {p : O → ℝ}
    (h : u.Reliable read p q ε) (hη : 0 ≤ η) (hr : η < q)
    (d : PostGate G J) (hd : d.Within η) :
    IsProbDist (u.noisy d.after 1 read) ∧ statDist (u.noisy d.after 1 read) p ≤ ε :=
  h η hη hr d.after (hd.close hη)

theorem Reliable.transfer {u : Net G J A B} {read : Wire B Q → O} {p z : O → ℝ}
    (h : u.Reliable read p q ε) {ν b : ℝ} (hp : statDist p z ≤ ν) (he : ε + ν ≤ b) :
    u.Reliable read z q b := by
  intro η hη hr d hd
  obtain ⟨ht, hs⟩ := h η hη hr d hd
  exact ⟨ht, (statDist_triangle _ p z).trans ((add_le_add hs hp).trans he)⟩

end Net

/-- Choosing a fixed approximation tolerance avoids an optimization
over discontinuous circuit lengths in (9.2). -/
def reducedRate (q μ : ℝ) (s : ℕ) : ℝ := (q - μ) / (s + 1)

theorem reducedRate_pos (s : ℕ) (h : μ < q) : 0 < reducedRate q μ s :=
  div_pos (sub_pos.mpr h) (by positivity)

theorem effective_rate (hη : 0 ≤ η) (h : η < reducedRate q μ s) : s * η + μ < q := by
  have hv := (lt_div_iff₀ (by positivity : 0 < (s : ℝ) + 1)).mp h
  nlinarith

namespace Implementation

variable [DecidableEq J] [Fintype O] [DecidableEq O] {L : Implementation G H s}

theorem Fits.transfer (h : L.Fits t w) (ha : L.Approximates μ) (hμ : 0 ≤ μ)
    (u : Net G J A B) (read : Wire B Q → O) (p : O → ℝ) (hu : u.Reliable read p q ε) :
    (L.compile u).Reliable read p (reducedRate q μ s) ε := by
  intro η hη hr d hd
  have hh := h.contract_close ha hη (hd.via (L.expand u).enumerate)
  have hx := hu _ (by positivity : 0 ≤ (s : ℝ) * η + μ) (effective_rate hη hr) _ hh
  rw [Implementation.compile, Net.noisy, Net.packed_run, L.run_expand]
  exact hx

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
