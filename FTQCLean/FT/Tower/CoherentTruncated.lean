/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent

/-!
# The level fault paths of Definition 15.1 with the book's truncated bad exRecs

Definition 15.1 of the book takes, for a fault path `Ω` of the level-`1` simulation, the level-`1`
fault path `Ω₁` to be the set of locations whose exRecs are bad, in the sense of Procedure 14.1
and Lemma 14.5 (bad *truncated* exRecs), and defines `Ω_l` by iterating. The coherent tower of
`FTQCLean.FT.Tower.Coherent` uses instead the untruncated level map `BitTower.ubadSet`, a
superset, because that map is local. This file defines the book's level maps for the
repetition-code tower of bit circuits and proves the statements the book attaches to the
definition:

* `BitTower.exists_confined_tbadSet`: by Lemma 14.5, the noisy simulation with the fault path `Φ`
  behaves as a noisy version of the circuit with faults only on `Ω₁` (the first sentence of the
  definition);
* `BitTower.outcome_eq_of_tcbad_eq_empty`: iterated, a fault path whose level-`l` fault path is
  trivial gives the ideal outcome (the closing sentence: "a circuit with only good level-`l`
  exRecs ... gives the correct answer");
* `BitTower.tcbad_subset_cbad`: the book's level fault paths are contained in those of the
  untruncated level map, so every fault path that is bad for the book is bad for
  `BitTower.cbad`.

The amplitude bound announced at the end of the definition is Theorem 15.5, stated in
`FTQCLean.FT.Tower.Coherent` with the untruncated level map.

**Scope restriction:** bit circuits and the repetition code of length `2 t + 1` (the tower
`BitTower.tower`), as in `FTQCLean.FT.Tower.Coherent`; Definition 15.1 is stated for an arbitrary
fault-tolerant simulation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), §15.8.2, Definition 15.1, with Procedure 14.1 and Lemma 14.5.
-/

open Finset

namespace BitTower

variable (t : ℕ) {Out : Type}

/-- **The level-`1` fault path** `Ω₁` of Definition 15.1 (Gottesman, §15.8.2): the locations of
`D` whose exRecs in `FT(D)` are bad for the fault path `Φ`, with the truncation of
Procedure 14.1. -/
def tbadSet (D : BitCircuit Out) (Φ : Finset (ft t D).L) : Finset D.L :=
  D.wiring.bad (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) t Φ

/-- The book's level map is contained in the untruncated level map of the coherent tower. -/
theorem tbadSet_subset_ubadSet (D : BitCircuit Out) (Φ : Finset (ft t D).L) :
    tbadSet t D Φ ⊆ ubadSet t D Φ :=
  DagExRec.Wiring.bad_subset_ubad t Φ

/-- **The level-`l` fault path** `Ω_l` of Definition 15.1 (Gottesman, §15.8.2), read at the
bottom of the tower: the book's level maps composed down from level `m` to level `0`. -/
def tcbad (C : BitCircuit Out) : (m : ℕ) → Finset (tower t C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => tcbad C m (tbadSet t (tower t C m) Φ)

@[simp]
theorem tcbad_zero (C : BitCircuit Out) (Φ : Finset (tower t C 0).L) : tcbad t C 0 Φ = Φ := rfl

theorem tcbad_succ (C : BitCircuit Out) (m : ℕ) (Φ : Finset (tower t C (m + 1)).L) :
    tcbad t C (m + 1) Φ = tcbad t C m (tbadSet t (tower t C m) Φ) := rfl

/-- **Definition 15.1, first sentence** (Gottesman, §15.8.2, by Lemma 14.5): for a fault path
`Φ` of `FT(D)` and faulty outputs confined to `Φ`, the noisy simulation has the outcome of `D`
run with faulty outputs confined to the level-`1` fault path `Ω₁ = tbadSet t D Φ`. -/
theorem exists_confined_tbadSet (D : BitCircuit Out) {Φ : Finset (ft t D).L}
    {F : (ft t D).L → Option Fault} (hF : (ft t D).Confined Φ F) :
    ∃ F₀ : D.L → Option Fault, D.Confined (tbadSet t D Φ) F₀ ∧
      (ft t D).outcome F = D.outcome F₀ := by
  obtain ⟨F₀, hF₀, hr⟩ := exists_sim (t := t) D.nodup (Φ := Φ) (F' := F) hF
  refine ⟨F₀, hF₀, ?_⟩
  change D.readout (dec t (run (ftProg t D.prog) F St.init).r) =
    D.readout (run D.prog F₀ St.init).r
  rw [hr]

/-- **Definition 15.1, last sentence** (Gottesman, §15.8.2): if the level-`m` fault path of
`Φ`, read at level `0`, is trivial, every run of the level-`m` simulation with faults confined
to `Φ`, whatever the faulty locations output, has the ideal outcome of `C`. -/
theorem outcome_eq_of_tcbad_eq_empty (C : BitCircuit Out) :
    ∀ (m : ℕ) (Φ : Finset (tower t C m).L) (F : (tower t C m).L → Option Fault),
      (tower t C m).Confined Φ F → tcbad t C m Φ = ∅ →
        (tower t C m).outcome F = C.outcome fun _ => none
  | 0, Φ, F, hF, h => by
    have hF0 : F = fun _ => none := funext fun l => hF l (by
      rw [tcbad_zero] at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    rfl
  | m + 1, Φ, F, hF, h => by
    obtain ⟨F₀, hF₀, hr⟩ := exists_confined_tbadSet t (tower t C m) hF
    exact hr.trans (outcome_eq_of_tcbad_eq_empty C m _ F₀ hF₀ h)

/-- The untruncated level fault paths grow with the fault path. -/
theorem cbad_mono (C : BitCircuit Out) :
    ∀ (m : ℕ) {Φ Ψ : Finset (tower t C m).L}, Φ ⊆ Ψ → cbad t C m Φ ⊆ cbad t C m Ψ
  | 0, _, _, h => h
  | m + 1, _, _, h => cbad_mono C m (DagExRec.Wiring.ubad_mono h)

/-- **The book's level fault paths are contained in the library's** (Definition 15.1): the
level-`0` fault path obtained with the truncated bad sets of the book is contained in the one
obtained with untruncated badness. -/
theorem tcbad_subset_cbad (C : BitCircuit Out) :
    ∀ (m : ℕ) (Φ : Finset (tower t C m).L), tcbad t C m Φ ⊆ cbad t C m Φ
  | 0, _ => subset_rfl
  | m + 1, Φ => (tcbad_subset_cbad C m _).trans
      (cbad_mono t C m (tbadSet_subset_ubadSet t (tower t C m) Φ))

/-- A fault path that is bad for the book (non-trivial level fault path) is bad for the
untruncated level map. -/
theorem cbad_ne_empty_of_tcbad_ne_empty (C : BitCircuit Out) (m : ℕ)
    {Φ : Finset (tower t C m).L} (h : tcbad t C m Φ ≠ ∅) : cbad t C m Φ ≠ ∅ := fun h' =>
  h (subset_empty.mp (h' ▸ tcbad_subset_cbad t C m Φ))

end BitTower
