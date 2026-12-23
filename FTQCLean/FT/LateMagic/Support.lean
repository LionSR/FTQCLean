/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicReduction
import FTQCLean.FT.Hamiltonian.UnivSupport
import FTQCLean.FT.Hamiltonian.DistLift
import FTQCLean.FT.LateMagic.Tower
/-!
# Level reduction and lifts of paths in the tower with late magic states

Lemma 14.5 and Theorem 14.6 with an injection prefix (Gottesman, Section 13.2, Section 14.3), for
the tower `LateMagic.jlevelW`: the statements of `QHam.exists_bornLawI_jbadToW` and
`QHam.spath_jlevelW` for the schedule with late encoders. The steps through one level are
`QHam.exists_bornLawI_jbad` and `QHam.spath_nextW`, which hold for the invariants
`LateMagic.JGood`.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open scoped ComplexOrder
open CSSTower HTower STower ATower MTower MInj DistillTower
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
open MTower MInj QFF DistillTower
open QHam MInj

section

variable {Out : Type}
variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **Level reduction of one logical record, down the scheduled tower**: the circuit of the
record `κ` at the level `n` with Pauli faults confined to `Φ` has the outcome distribution of
the circuit of `κ` with Pauli faults confined to `jbadToW M n Φ`. -/
theorem exists_bornLawI_jbadToW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool) (n : ℕ) {Φ : Finset (jlevelW M n).B.L}
    {F : (jlevelW M n).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : (jlevel0 M).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ → G l = 0) ∧
      bornLawI (((jlevel0 M).toI σ).slice κ) ((jlevel0 M).toI σ).inp G =
        bornLawI (((jlevelW M n).toI σ).slice κ) ((jlevelW M n).toI σ).inp F := by
  induction n with
  | zero =>
    obtain ⟨G, hG, e⟩ := exists_bornLawI_fillW (jlevel0 M) M.sched hσ κ F
    refine ⟨G, fun l hl => hG l fun x hx => hF x fun hxΦ => hl ?_, e⟩
    exact mem_image.mpr ⟨x, hxΦ, hx⟩
  | succ n ih =>
    obtain ⟨G₁, hG₁, e₁⟩ :=
      exists_bornLawI_fillW (jlevelW M n).next (isSched_linjTime M n) hσ κ F
    obtain ⟨G₂, hG₂, e₂⟩ := exists_bornLawI_jbad (jlevelW M n) (jgood_levelW M n) hσ κ
      (Φ := Φ.image (wattr (jlevelW M n).next.B.prog ((jlevelW M n).linjTime (jtimeW M n))))
      (F := G₁) fun l hl => hG₁ l fun x hx => hF x fun hxΦ => hl (mem_image.mpr ⟨x, hxΦ, hx⟩)
    obtain ⟨G, hG, e⟩ := ih (Φ := jbadW (jlevelW M n) (jtimeW M n) Φ) hG₂
    exact ⟨G, hG, e.trans (e₂.trans e₁)⟩

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The lift of a path to every level of the scheduled tower with injection**: a path of the
slice `κ'` of the level `0` avoiding `Ψ₀`, from the placed register frame `X^{u.1} Z^{u.2}`,
lifts, for any two fault paths of the level `n` whose level-`0` bad sets lie in `Ψ₀`, to a path
of the slice `κ'` of the level `n` avoiding both, from the placed register frame
`X^{u.1} Z^{u.2}`, whose record flip the decoder of the level turns into the record flip of the
given path. -/
theorem spath_jlevelW (M : MagicIn A R) (σ : Matrix (R → F2) (R → F2) ℂ) (κ' : A.C.L → Bool)
    {Ψ₀ : Finset (jlevel0 M).B.L} {u : Fr R} {wf : Fr (jlevel0 M).B.Q}
    {Fl : (jlevel0 M).B.L → Bool}
    (hpath : SPath (((jlevel0 M).toI σ).slice κ').basis (((jlevel0 M).toI σ).slice κ').had
      (((jlevel0 M).toI σ).slice κ').ph Ψ₀ (jlevel0 M).B.prog
      (ext (jlevel0 M).ι u.1, ext (jlevel0 M).ι u.2) wf Fl) :
    ∀ (n : ℕ) (Φ Φ' : Finset (jlevelW M n).B.L), jbadToW M n Φ ∪ jbadToW M n Φ' ⊆ Ψ₀ →
      ∃ (W' : Fr (jlevelW M n).B.Q) (F' : (jlevelW M n).B.L → Bool),
        SPath (((jlevelW M n).toI σ).slice κ').basis (((jlevelW M n).toI σ).slice κ').had
          (((jlevelW M n).toI σ).slice κ').ph (Φ ∪ Φ') (jlevelW M n).B.prog
          (ext (jlevelW M n).ι u.1, ext (jlevelW M n).ι u.2) W' F' ∧
        ∀ ρ, (jlevelW M n).roK κ' (ρ + regRec (jlevelW M n).B.prog F') =
          (jlevelW M n).roK κ' ρ + (regRec (jlevel0 M).B.prog Fl : A.C.L → Bool)
  | 0, Φ, Φ', hΦ => by
    obtain ⟨h, hro⟩ := spath_fillW (jlevel0 M) M.sched σ κ' hpath
      (Φ := Φ) (Φ' := Φ') hΦ
    exact ⟨_, _, h, hro⟩
  | n + 1, Φ, Φ', hΦ => by
    obtain ⟨W, F₁, hs, hro⟩ := spath_jlevelW M σ κ' hpath n
      (jbadW (jlevelW M n) (jtimeW M n) Φ) (jbadW (jlevelW M n) (jtimeW M n) Φ') hΦ
    obtain ⟨W', F', hs', hro'⟩ := spath_nextW (jgood_levelW M n) (isSched_linjTime M n) σ κ' hs
      (Φ := Φ) (Φ' := Φ') subset_rfl
    refine ⟨W', F', hs', fun ρ => ?_⟩
    obtain ⟨ρ', h1, h2⟩ := hro' ρ
    exact h1.trans ((hro ρ').trans (congrArg (· + _) h2.symm))

end

end LateMagic
