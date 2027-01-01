import FTQCLean.Quantum.BoundMagic.EveryN

/-! Regression checks for multi-qubit bound magic (`BoundMagic/EveryN.lean` and `MultiQubit.lean`). -/

open BoundMagic Matrix

example : boundSet Unit = stabSet Unit :=
  boundSet_unit_eq_stabSet

example : rhoB (Fin 3) ∈ boundSet (Fin 3) :=
  rhoB_mem_boundSet (by decide)

example : rhoB (Fin 3) ∉ stabSet (Fin 3) :=
  rhoB_not_mem_stabSet (by decide) (by decide)

example : tensorOp (rhoB (Fin 3)) (zeroState Unit) ∉ stabSet (Fin 3 ⊕ Unit) :=
  tensorOp_rhoB_zeroState_not_mem_stabSet (by decide) (by decide)

-- Explicit even-`n` bound magic (`n = 4` and `n = 6`)
example : rhoBAll (Fin 4) ∈ boundSet (Fin 4) :=
  rhoBAll_mem_boundSet (by decide)

example : rhoBAll (Fin 4) ∉ stabSet (Fin 4) :=
  rhoBAll_not_mem_stabSet (by decide)

example : rhoBAll (Fin 6) ∈ boundSet (Fin 6) :=
  rhoBAll_mem_boundSet (by decide)

example : rhoBAll (Fin 6) ∉ stabSet (Fin 6) :=
  rhoBAll_not_mem_stabSet (by decide)

-- Full multi-qubit asymptotic and exact bound magic for every `n ≥ 3` (odd and even)
example {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι) :
    rhoBAll ι ∉ stabSet ι ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → F2) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : QubitOp κ, Reach (rhoBAll ι) κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  bound_magic_every_n hn

example {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι) :
    rhoBAll ι ∉ stabSet ι ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : QubitOp κ), Reach (rhoBAll ι) κ X →
        ∀ ψ : (κ → F2) → ℂ, star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • pureProj ψ :=
  bound_magic_exact_every_n hn
