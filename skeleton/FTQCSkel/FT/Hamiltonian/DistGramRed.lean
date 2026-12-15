/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistLeafTwist

/-!
# The coherent level reduction of Pauli-instrument runs

Lemma 14.5 reduces the outcome distribution of a level with Pauli faults to that of the level
below with the faults of the bad locations (`QHam.exists_bornLawI_jbadToW`). Lemma 15.7 needs
the same reduction for the decoded Gram form of a *pair* of runs with Pauli instruments
(`QHam.pinstM`), whose bad sets lie in the input waits of the raw magic states: the Gram form at
the level `n + 1` is a constant times the Gram form at the level `n` of the runs with the
reduced faults.

The reduced faults are explicit, so that the same Pauli operator on the raw register serves
every input state and both runs of a pair:
* `QHam.pinstF`: the Pauli fault of a Pauli instrument, its record flip moved into the flip of
  the recorded bit;
* `QHam.redFill`: the faults of the waits of a filled circuit moved to the attributed locations
  (`QHam.wfault`, with the operations of the program);
* `QHam.redW`: one level of the scheduled tower, the waits removed and then the deterministic
  Lemma 14.5 with an injection prefix (`CTower.simJ`, `CFrame.injG`), which does not depend on
  the input state;
* `QHam.redP`, `QHam.redPTo`: the reduced Pauli instruments of one level and of all levels;
* `QHam.leafP`: the *leaf Pauli*, the frame on the raw register read off the reduced faults at
  the input waits of the raw magic states.

## Main statements

* `QHam.bornLawI_redW`: the explicit reduction preserves the outcome distribution on every
  input (the witness of `QHam.exists_bornLawI_jbad` and `QHam.exists_bornLawI_fillW`, fixed).
* `QHam.exists_pframe_pinst`: a run with Pauli instruments is a monomial frame of the ideal run.
* `QHam.exists_gram_redW`: the coherent level reduction of the Gram form of a pair of
  Pauli-instrument runs with leaf bad sets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5 and Theorem 14.6 (level reduction), Section 13.2 (injection, L11774, L11813),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

section Gen

variable {L : Type} [DecidableEq L]

/-- **The Pauli fault of a Pauli instrument** on the fault path `Ψ` (`QHam.pinstOp`): the Pauli
operator of the instrument after the location, and its record flip added to the flip of the
recorded bit in both pictures; trivial off `Ψ`. -/
def pinstF (Ψ : Finset L) (g : L → Fault × Bool × Bool) (l : L) : Fault :=
  if l ∈ Ψ then
    (((g l).1.1.1, xor (g l).1.1.2 (g l).2.1), ((g l).1.2.1, xor (g l).1.2.2 (g l).2.1))
  else 0

theorem pinstF_of_notMem {Ψ : Finset L} (g : L → Fault × Bool × Bool) {l : L} (hl : l ∉ Ψ) :
    pinstF Ψ g l = 0 :=
  ite_eq_right_of_eq_false _ _ (eq_false hl)

end Gen

section Fill

variable {Out : Type}

/-- **The faults of the waits of a filled circuit, moved to the attributed locations**: the
faults `QHam.wfault` with the operations of the program. -/
noncomputable def redFill (D : STower.Circuit Out) (τ : D.L → ℕ) (G : (wfill D τ).L → Fault) :
    D.L → Fault :=
  wfault G (opOf D)

/-- The moved faults vanish at a location to which no fault is attributed. -/
theorem redFill_eq_zero (D : STower.Circuit Out) (τ : D.L → ℕ) (G : (wfill D τ).L → Fault)
    {l : D.L} (hl : ∀ x, wattr D.prog τ x = l → G x = 0) : redFill D τ G l = 0 := by
  simp only [redFill, wfault]
  rw [hl (Sum.inl l) rfl, Finset.sum_eq_zero fun c hc => ?_, add_zero]
  rw [hl (Sum.inr c) (Finset.mem_filter.mp hc).2, emb_zero]

/-- **The waits removed from the record distribution, with explicit faults**: the distribution
of the records of the locations of `D` in the filled circuit with Pauli faults `G` is the
record distribution of `D` with the moved faults `QHam.redFill`, on every input. -/
theorem recDistI_redFill (D : STower.Circuit Out) (τ : D.L → ℕ) (hτ : IsSched D.prog τ)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (G : (wfill D τ).L → Fault) (r : D.L → Bool) :
    ∑ ρ' : (wfill D τ).L → Bool,
      (if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) =
        recDistI D ρ (redFill D τ G) r := by
  have hop : ∀ y ∈ D.prog, opOf D y.1 = y.2 := fun y hy => opOf_eq' D hy
  suffices h : (fun r : D.L → Bool => ∑ ρ' : (wfill D τ).L → Bool,
      if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) =
        recDistI D ρ (redFill D τ G) from congrFun h r
  refine eq_of_fhat_eq fun a => ?_
  have hm : fhat (fun r : D.L → Bool => ∑ ρ' : (wfill D τ).L → Bool,
      if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) a =
        fhat (recDistI (wfill D τ) ρ G) (Sum.elim a fun _ => false) := fhat_marg _ a
  rw [hm]
  refine (fourier_recDistI (wfill D τ) ρ G _).trans
    (Eq.trans ?_ (fourier_recDistI D ρ _ a).symm)
  have e1 := sback_wprog (P := D.prog) (τ := τ) hτ D.nodup (Sum.elim D.basis fun _ => false)
    (Sum.elim D.had fun _ => false) (Sum.elim D.ph fun _ => false)
    (Sum.elim D.dg fun _ => false) (Sum.elim a fun _ => false) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) G (opOf D) hop (some (0, 0, 0))
  have e2 := pmatO_sback_sortP D.basis D.had D.ph D.dg a (wfault G (opOf D)) τ hτ
    (fun y _ => lt_wsteps τ y.1) D.nodup (some (0, 0, 0))
  exact congrArg (fun M => (trace (ρ * M)).re) ((congrArg pmatO e1).trans e2)

/-- **The waits removed from the outcome distribution, with explicit faults**: the filled
circuit with Pauli faults `G` has the outcome distribution of the circuit with the moved faults
`QHam.redFill`, on every input. -/
theorem bornLawI_redFill [DecidableEq Out] (D : STower.Circuit Out) (τ : D.L → ℕ)
    (hτ : IsSched D.prog τ) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (G : (wfill D τ).L → Fault) :
    bornLawI D ρ (redFill D τ G) = bornLawI (wfill D τ) ρ G := by
  funext x
  simp only [bornLawI, ← recDistI_redFill D τ hτ ρ G]
  have h : ∀ r : D.L → Bool, (if D.readout r = x then ∑ ρ' : (wfill D τ).L → Bool,
      (if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) else 0) =
        ∑ ρ' : (wfill D τ).L → Bool, if (fun l => ρ' (Sum.inl l)) = r then
          (if D.readout (fun l => ρ' (Sum.inl l)) = x then recDistI (wfill D τ) ρ G ρ' else 0)
          else 0 := by
    intro r
    split_ifs with hr
    · refine Finset.sum_congr rfl fun ρ' _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · refine (Finset.sum_eq_zero fun ρ' _ => ?_).symm
      split_ifs with h1 h2 <;> simp_all
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

end Fill

section Level

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **One level of the explicit reduction**: the faults `G` of the next level with its waits,
moved off the waits (`QHam.redFill`) and then simulated by the faults of the bad locations of
the level (`CTower.simJ`, the deterministic Lemma 14.5 with an injection prefix on the circuit
of the record `κ'`). -/
noncomputable def redW (lv : JLevel A R) (τ : lv.B.L → ℕ) (κ' : A.C.L → Bool)
    (Φ : Finset (lv.nextW τ).B.L) (G : (lv.nextW τ).B.L → Fault) : lv.B.L → Fault :=
  CTower.simJ lv (Φ.image (wattr lv.next.B.prog (lv.injTime τ)))
    (fun _ => redFill lv.next.B (lv.injTime τ) G) κ'

/-- The reduced faults vanish off the bad locations. -/
theorem redW_eq_zero (lv : JLevel A R) (τ : lv.B.L → ℕ) (κ' : A.C.L → Bool)
    (Φ : Finset (lv.nextW τ).B.L) (G : (lv.nextW τ).B.L → Fault) {l : lv.B.L}
    (hl : l ∉ jbadW lv τ Φ) : redW lv τ κ' Φ G l = 0 :=
  ite_eq_right_of_eq_false _ _ (eq_false hl)

/-- **The explicit level reduction preserves the outcome distribution** (Lemma 14.5 and
Theorem 14.6 with an injection prefix): the circuit of the record `κ'` at the next level with
its waits, with Pauli faults `F` confined to `Φ`, has the outcome distribution of the circuit of
`κ'` at the level with the faults `QHam.redW`, on every input density `σ`. -/
theorem bornLawI_redW (lv : JLevel A R) (hg : JGood A lv) {τ : lv.B.L → ℕ}
    (hτ : IsSched lv.next.B.prog (lv.injTime τ)) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ' : A.C.L → Bool) {Φ : Finset (lv.nextW τ).B.L}
    {F : (lv.nextW τ).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    bornLawI ((lv.toI σ).slice κ') (lv.toI σ).inp (redW lv τ κ' Φ F) =
      bornLawI (((lv.nextW τ).toI σ).slice κ') ((lv.nextW τ).toI σ).inp F := by
  have hP : PrepFirstS (Set.range lv.ι) lv.fP := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ').prepFirst
  have hF' : ∀ s, s ∉ Φ.image (wattr lv.next.B.prog (lv.injTime τ)) →
      redFill lv.next.B (lv.injTime τ) F s = 0 := fun s hs =>
    redFill_eq_zero _ _ _ fun x hx => hF x fun hxΦ => hs (mem_image.mpr ⟨x, hxΦ, hx⟩)
  have h2 := CFrame.bornLawI_injG (C := fixT ((lv.toI σ).slice κ') lv.regT) hg.inj hP
    (wl := lv.wl) (fun r => firstOn_fixP (lv.mem_regT r) (hg.first r))
    (fun r => (hg.wlf κ' r).1) (fun r => (hg.wlf κ' r).2) hσ hF'
  exact ((bornLawI_fixT ((lv.toI σ).slice κ') lv.range_subset_regT (hg.pf κ') (lv.toI σ).inp
    (redW lv τ κ' Φ F)).symm.trans h2).trans
    (bornLawI_redFill ((lv.next.toI σ).slice κ') (lv.injTime τ) hτ (lv.next.toI σ).inp F)

end Level

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The reduced Pauli instruments of one level**: the Pauli instruments `g` on `Φ` at the
level `n + 1`, as Pauli faults (`QHam.pinstF`), reduced to the level `n` (`QHam.redW`), with no
record flip and no outcome sign. -/
noncomputable def redP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) (n + 1)).B.L)
    (g : (jlevelW (compMagic A M F) (n + 1)).B.L → Fault × Bool × Bool) :
    (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool :=
  fun l => (redW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) κ' Φ
    (pinstF Φ g) l, false, false)

/-- **The reduced Pauli instruments at the level `0`**: the fault path and the Pauli instruments
of the level `n`, reduced level by level (`QHam.redP`, on the bad sets `QHam.jbadW`). -/
noncomputable def redPTo (κ' : (compW A M F).C.L → Bool) :
    (n : ℕ) → Finset (jlevelW (compMagic A M F) n).B.L →
      ((jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) →
        Finset (jlevelW (compMagic A M F) 0).B.L ×
          ((jlevelW (compMagic A M F) 0).B.L → Fault × Bool × Bool)
  | 0, Φ, g => (Φ, g)
  | n + 1, Φ, g => redPTo κ' n (jbadW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) Φ)
      (redP A M F κ' n Φ g)

/-- **The leaf Pauli of Pauli instruments at the level `0`**: the `X` and `Z` bits, on the raw
magic qubit `r`, of the faults moved to its input wait from the waits attributed to it. -/
noncomputable def leafP0 (Φ₀ : Finset (jlevelW (compMagic A M F) 0).B.L)
    (g₀ : (jlevelW (compMagic A M F) 0).B.L → Fault × Bool × Bool) : Fr (Rm × F.Lv) :=
  (fun r => toF (faultX (opOf (jlevel0 (compMagic A M F)).B (Sum.inl r))
      (redFill (jlevel0 (compMagic A M F)).B (seqTime (jlevel0 (compMagic A M F)).B)
        (pinstF Φ₀ g₀) (Sum.inl r))) ((jlevel0 (compMagic A M F)).ι r),
    fun r => toF (faultZ (opOf (jlevel0 (compMagic A M F)).B (Sum.inl r))
      (redFill (jlevel0 (compMagic A M F)).B (seqTime (jlevel0 (compMagic A M F)).B)
        (pinstF Φ₀ g₀) (Sum.inl r))) ((jlevel0 (compMagic A M F)).ι r))

/-- **The leaf Pauli of Pauli instruments at the level `n`**: the leaf Pauli of their reduction
to the level `0`. -/
noncomputable def leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) : Fr (Rm × F.Lv) :=
  leafP0 A M F (redPTo A M F κ' n Φ g).1 (redPTo A M F κ' n Φ g).2

variable {A M F}

-- SKEL unit=g15.dtw_gram size=M route=push the instruments forward through the ideal locations
/-- **A Pauli-instrument run is a monomial frame of the ideal run**: pushing the Pauli operators,
record flips and outcome signs of the instruments forward through the ideal locations gives one
frame `V` with unit cell phases mapping the ideal run from `ψ` to the run with the
instruments from `ψ`, for every `ψ`. -/
theorem exists_pframe_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ V : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q,
      (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧ ∀ ψ,
        runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ =
          V.act (runW A M F n (pinstM ((lvn A M F n).slice κ') ∅ g) ψ) := by
  sorry

-- SKEL unit=g15.dtw_gram size=L route=frames of the two runs, decoder per rectangle; unit file
/-- **The coherent level reduction of a pair of Pauli-instrument runs** (Lemma 14.5 in Gram
form, Lemma 15.7). For Pauli instruments `g` on `Φ` and `g'` on `Φ'` at the level `n + 1`,
whose level-`0` bad sets lie in the input waits of the raw magic states, the decoded Gram form
of their runs is one constant `j` times the decoded Gram form at the level `n` of the runs with
the reduced Pauli instruments `QHam.redP` on the bad sets `QHam.jbadW`, for all inputs `ψ`, `φ`
and every logical record `κ`. -/
theorem exists_gram_redW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) (n + 1)).B.L}
    (hΦ : jbadToW (compMagic A M F) (n + 1) Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) (n + 1) Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) (n + 1)).B.L → Fault × Bool × Bool) :
    ∃ j : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F (n + 1)).slice κ'))
          (runW A M F (n + 1) (pinstM ((lvn A M F (n + 1)).slice κ') Φ g) ψ)
          (runW A M F (n + 1) (pinstM ((lvn A M F (n + 1)).slice κ') Φ' g') φ) κ =
        j * gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ')
            (jbadW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) Φ)
            (redP A M F κ' n Φ g)) ψ)
          (runW A M F n (pinstM ((lvn A M F n).slice κ')
            (jbadW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) Φ')
            (redP A M F κ' n Φ' g')) φ) κ := by
  sorry

end QHam
