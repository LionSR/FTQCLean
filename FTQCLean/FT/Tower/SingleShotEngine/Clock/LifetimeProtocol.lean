/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.LifetimeEnd
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordSchedule

/-!
# The data lifetimes of a protocol end with a measurement

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) counts as a location every time step in
which a qubit experiences only noise. `FTQCLean.FT.Tower.SingleShotEngine.Clock.LifetimeEnd` shows,
for a well-formed schedule, that every data lifetime of the engine ends with a measurement and has a
counted location at every time step from its first location to that measurement. This file
states this on the clock of a menu of a protocol (`SingleShotCSS.CSSProtocol.menuLayout`), for
the engine `CSSProtocol.physSpec` of the protocol, and proves it with no hypothesis for the
protocols of compiled logical Clifford+T circuits (`SingleShotCSSFamily.ctTeleProtocol`), the
protocols of the headline statement
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale`: their schedules
are well formed (`SingleShotCSSFamily.isWellScheduled_ctTeleProtocol`).

## Main statements

* `SingleShotCSS.CSSProtocol.menu_exists_meas_last_pairName`: for a protocol with a well-formed
  schedule, every data lifetime of its engine ends with a measurement, and on the clock of a
  menu it has a counted location at every time step after the first time step
  `(c' + 1) period (s S₀ + 2)` of the protocol step `c'` of the injection of its pair, up to that
  measurement.
* `SingleShotCSSFamily.ctTeleProtocol_menu_exists_meas_last_pairName`: the same for the protocol
  of a compiled logical Clifford+T circuit, with no hypothesis.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: a
time step in which a qubit experiences only noise is a wait location) and Sections 5–7.
-/

open Finset SingleShotCirc SingleShotSpace

namespace SingleShotCSS.CSSProtocol

open SingleShotBlocks HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The data lifetimes of a protocol end with a measurement, located at every time step up to
it, on the clock of a menu** (Gottesman `arXiv:1310.2984v3`, line 95: a time step in which a
qubit experiences only noise is a wait location; Sections 5–7). For a protocol whose schedule is
well formed (`SingleShotBlocks.IsWellScheduled`), the lifetime `Spec.pairName c o` of qubit `o`
of pair `c` in the engine `Pr.physSpec hinj d` has an operation `x` of `Spec.progJ` that
* is the measurement of the lifetime, labelled by the read-out `r` of its qubit at a round
  boundary: the transversal measurement of its block (`Spec.ReadAt`) at a boundary before the
  last, or the final read-out of its block, live at the end (`Spec.EndLive`);
* is the last operation on the lifetime: every operation of `Spec.progJ` on the lifetime is a
  counted cell at a time step of the clock of the menu no later than that of `r`;
* closes a run of locations: at every time step `u` of the clock of the menu after the first time
  step `t₀ = (c' + 1) period (s S₀ + 2)` of the protocol step `c' = finAddFlip c` of the injection
  of pair `c`, and up to the time step of `r`, an operation of `Spec.progJ` labelled by a counted
  cell at the time step `u` acts on the lifetime.
The first location on the lifetime is at `t₀ + 1`
(`SingleShotCSS.CSSProtocol.menu_located_pairName`). -/
theorem menu_exists_meas_last_pairName
    (hw : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (c : Fin (Nt + Ni))
    (o : Qb κ ι ⊕ Qb κ ι) :
    ∃ x ∈ (Pr.physSpec hinj d).progJ,
      x.2 = CSSTower.Op.meas ((Pr.physSpec hinj d).pairName c o) ∧
      ∃ r : RLoc (Fin B) (Qb κ ι) Pr.rounds, x.1 = .inl (.inr r) ∧
        r.2 = ((Pr.physSpec hinj d).pairBlock c o, Sum.elim id id o) ∧
        (((r.1 : ℕ) < Pr.rounds ∧ (Pr.physSpec hinj d).ReadAt r.1 r.2.1) ∨
          ((r.1 : ℕ) = Pr.rounds ∧ (Pr.physSpec hinj d).EndLive r.2.1)) ∧
        (∀ y ∈ (Pr.physSpec hinj d).progJ, (Pr.physSpec hinj d).pairName c o ∈ y.2.supp →
          ∃ c₁, y.1 = .inl c₁ ∧ (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c₁)) ≤
            (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl (.inr r)))) ∧
        ∀ u, ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) < u →
          u ≤ (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl (.inr r))) →
          ∃ y ∈ (Pr.physSpec hinj d).progJ, ∃ c₁, y.1 = .inl c₁ ∧
            (Pr.physSpec hinj d).pairName c o ∈ y.2.supp ∧
            (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c₁)) = u := by
  obtain ⟨x, hx, hx₂, ⟨b, hb, -, hcase⟩, hlast, hcov⟩ :=
    (Pr.physSpec hinj d).exists_meas_last_pairName hw Pr.period c o
  refine ⟨x, hx, hx₂, (b, _, _), hb, rfl, hcase, fun y hy hs => ?_, fun u h₁ h₂ => ?_⟩
  · obtain ⟨⟨c₁, hc₁⟩, -⟩ := (Pr.physSpec hinj d).counted_of_mem_progJ_pairName Pr.period hy hs
    refine ⟨c₁, hc₁, (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c₁).trans_le ?_⟩
    rw [Pr.menuLayout_time_eq_clockTime hinj d, ← hc₁]
    have h := hlast y hy hs
    rwa [hb] at h
  · have hK : ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) =
        (Pr.period + (Pr.physSpec hinj d).pairRound c) * (Pr.s * Pr.S₀ + 2) := by
      rw [pairRound_physSpec]
      ring
    rw [Pr.menuLayout_time_eq_clockTime hinj d] at h₂
    obtain ⟨y, hy, ⟨c₁, hc₁⟩, hs, hu⟩ := hcov u (hK ▸ h₁) (by rw [hb]; exact h₂)
    refine ⟨y, hy, c₁, hc₁, hs, (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c₁).trans ?_⟩
    rw [← hc₁, hu]

end SingleShotCSS.CSSProtocol

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean FTQCLean.Tower CliffordWord

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The data lifetimes of the protocol of a compiled logical Clifford+T circuit end with a
measurement, located at every time step up to it, on the clock of a menu** (Gottesman
`arXiv:1310.2984v3`, line 95: a time step in which a qubit experiences only noise is a wait
location; Sections 5–7). For the protocol `Pr = F.ctTeleProtocol …` of the headline statement
`exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale`, its engine
`Pr.physSpec (CnotCompile.injective_init hB) d`, every menu and every qubit `o` of every pair
`c`, the conclusions of `SingleShotCSS.CSSProtocol.menu_exists_meas_last_pairName` hold with no
hypothesis: the schedule of the protocol is well formed (`isWellScheduled_ctTeleProtocol`). -/
theorem ctTeleProtocol_menu_exists_meas_last_pairName (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (d : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).PhysData)
    (alt : Fin (2 * (ttPairs (by omega) Ct).length) → PairPrep (F.H m))
    (Zs : Fin (2 * (ttPairs (by omega) Ct).length + Np) → PairTower Unit (Qb (κ m) (ι m)))
    (c : Fin (2 * (ttPairs (by omega) Ct).length + Np)) (o : Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m)) :
    let Pr := F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct
    let Sp := Pr.physSpec (CnotCompile.injective_init hB) d
    ∃ x ∈ Sp.progJ, x.2 = CSSTower.Op.meas (Sp.pairName c o) ∧
      ∃ r : RLoc (Fin B) (Qb (κ m) (ι m)) Pr.rounds, x.1 = .inl (.inr r) ∧
        r.2 = (Sp.pairBlock c o, Sum.elim id id o) ∧
        (((r.1 : ℕ) < Pr.rounds ∧ Sp.ReadAt r.1 r.2.1) ∨
          ((r.1 : ℕ) = Pr.rounds ∧ Sp.EndLive r.2.1)) ∧
        (∀ y ∈ Sp.progJ, Sp.pairName c o ∈ y.2.supp →
          ∃ c₁, y.1 = .inl c₁ ∧ (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c₁)) ≤
            (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl (.inr r)))) ∧
        ∀ u, ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) < u →
          u ≤ (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl (.inr r))) →
          ∃ y ∈ Sp.progJ, ∃ c₁, y.1 = .inl c₁ ∧ Sp.pairName c o ∈ y.2.supp ∧
            (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c₁)) = u :=
  (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).menu_exists_meas_last_pairName
    (CnotCompile.injective_init hB) d
    (F.isWellScheduled_ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct) alt Zs c o

end SingleShotCSSFamily
