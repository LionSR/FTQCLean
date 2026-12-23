/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.PhysicalThreshold

/-!
# Independent physical occurrence draws and local post-gate maps

Definitions 5 through 8 use one draw per occupied location, including
memory gates. These lemmas separate that draw from the deterministic
choice of operations conditional on the complete set of faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

open PhysicalClock

variable {η : ℝ}

def coins (L : Type) [Fintype L] [DecidableEq L] (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    FaultRecordLaw L Unit where
  joint F _ := faultWeight (fun _ => η) F
  rates _ := η
  joint_nonneg F _ := faultWeight_nonneg (fun _ => h₀) (fun _ => h₁) F
  stochastic := by
    simpa only [Fintype.sum_unique] using
      isLocalStochastic_faultWeight (p := fun _ : L => η) (fun _ => h₀) (fun _ => h₁)

def independent {L : Type} [Fintype L] [DecidableEq L] (η : ℝ)
    (out : Finset L → O → ℝ) (o : O) : ℝ :=
  ∑ F : Finset L, η ^ F.card * (1 - η) ^ Fᶜ.card * out F o

theorem independent_eq {L : Type} [Fintype L] [DecidableEq L] (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (out : Finset L → O → ℝ) :
    independent η out = mix (coins L η h₀ h₁) (fun x => out x.1) := by
  funext o
  simp only [independent, mix, Fintype.sum_prod_type, Fintype.sum_unique,
    coins, faultWeight, prod_const]

/-- A product of post-gate noise channels at a time slice. Their choice
can depend on the whole fault set, even at earlier and later times. -/
structure PostGate (G : Alphabet Q) (J : Type) where
  noise : J → ∀ g, Device Q (G.output g) (G.output g)
  complete : ∀ j g, (noise j g).IsTP

def PostGate.after (d : PostGate G J) : Hardware G J where
  replace j g := (d.noise j g).comp (G.gate g)
  complete j g := (d.complete j g).comp (G.complete g)

variable {m r : ℕ} {P : Book G S m} {c : Coding Q S}
    [DecidableEq J] [DecidableEq O]

def Book.after_law (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (f : Wire B Q → O) (η : ℝ)
    (d : Finset (P.Occurrence r u) → PostGate G (sites m r J)) : O → ℝ :=
  independent η fun F => SupportedChannel.born (f ∘ c.outcome r B)
    (((P.compile r u).run (P.flag u F) (d F).after).map 1)

theorem Book.Accurate.after [Fintype O] {u : Net G J start B} {f : Wire B Q → O}
    {ε q : ℝ} (h : P.Accurate c r u f q ε) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : Finset (P.Occurrence r u) → PostGate G (sites m r J)) :
    IsProbDist (P.after_law c r u f η d) ∧
      statDist (P.after_law c r u f η d) (u.expected f) ≤ ε := by
  rw [Book.after_law, independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun x => (d x.1).after)

end

end FTQCLean.AharonovBenOr.LevelReduction
