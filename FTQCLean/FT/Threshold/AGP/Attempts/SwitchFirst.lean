/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Tower
import FTQCLean.FT.Threshold.CSSCircuit.SelectSwitchFirst

/-!
# The switches of the simulation with attempts come first

The simulation with attempts `AGP.Compile.ftN` makes two kinds of choices. After the attempts of a
verified ancilla it chooses one of them; its slot is a block of an EC gadget, whose switch is a
wait of the gadget, and the qubits of the attempts are used afterwards only by their placeholders,
which come after every site (`AGP.Compile.time_lt_placeholder`). After the block of a location of
`D` it makes the encoded choices of `D`; the switch of an encoded slot qubit is the wait gadget of
the switch in `D`, and a later use of an encoded attempt qubit lies in the block of a later use in
`D`. So the switches of the simulation come before the later uses of the attempts if those of `D`
do (`AGP.Compile.switchFirst_ftN`), and every level of the tower has them
(`AGP.Compile.switchFirst_towerSel`).

## Main statements

* `AGP.Compile.switchFirst_ftN`: **the switches of the simulation with attempts come before the
  later uses of the attempts**, if those of `D` do.
* `AGP.Compile.switchFirst_towerSel`: every level of the tower has its switches first.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 10.1, 10.2.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select)
open CSSTower.Circuit (nextUse_eq_some_iff eq_of_time_eq)

section Encode

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))

/-- **The pairs of two encoded blocks of the same length** are the copies of the pairs of the
blocks. -/
theorem mem_zip_encBlk {qs bs : List Q} (h : qs.length = bs.length) {p : FQ P × FQ P}
    (hp : p ∈ (encBlk P qs).zip (encBlk P bs)) :
    ∃ q b, (q, b) ∈ qs.zip bs ∧ ∃ k : Fin 7, p = ((Sum.inl q, k), (Sum.inl b, k)) := by
  induction qs generalizing bs with
  | nil => simp [encBlk] at hp
  | cons q qs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [encBlk, List.flatMap_cons] at hp
      rw [List.zip_append (by simp)] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [List.ofFn_eq_map, List.ofFn_eq_map, List.zip_map'] at hp
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
        exact ⟨q, b, List.mem_cons_self, k, rfl⟩
      · obtain ⟨q', b', h', k, rfl⟩ := ih (Nat.succ.inj h) hp
        exact ⟨q', b', List.mem_cons_of_mem _ h', k, rfl⟩

end Encode

variable {Out : Type} (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ)

/-- The operation of `FT(D)` at a site. -/
local notation "opAt" => siteLoc D.prog D.basis zf

variable {D zf M} in
/-- **The pairs of an encoded choice**: a slot qubit and the qubit at its position in an attempt
are the copies, in one qubit of the code, of such a pair of the choice of `D`. -/
theorem mem_zip_liftSel {x : D.L × CSSTower.Op D.Q} {g₀ : Select D.Q D.L} {a : Fin (g₀.N + 1)}
    (hlen : (g₀.blk a).length = g₀.slot.length) {p : QN D.prog M × QN D.prog M}
    (hp : p ∈ (liftSel M (encSel D.prog D.sel D.basis zf x g₀)).slot.zip
      ((liftSel M (encSel D.prog D.sel D.basis zf x g₀)).blk a)) :
    ∃ q b, (q, b) ∈ g₀.slot.zip (g₀.blk a) ∧ ∃ k : Fin 7,
      p = (Sum.inl (Sum.inl q, k), Sum.inl (Sum.inl b, k)) := by
  simp only [liftSel, encSel, List.zip_map, List.mem_map] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q, b, h, k, rfl⟩ := mem_zip_encBlk D.prog hlen.symm hp'
  exact ⟨q, b, h, k, rfl⟩

/-- **The switches of the simulation with attempts come before the later uses of the attempts**,
if those of `D` do: the switch of a verified ancilla is a wait of its EC gadget, before the
placeholders of its attempts, and the switch of an encoded choice of `D` is the wait gadget of
the switch in `D`, before the blocks of the later uses in `D` of the attempts. -/
theorem switchFirst_ftN (hS : D.IsSwitched) (hW : D.SwitchFirst) :
    (ftN D zf M).SwitchFirst := by
  refine CSSTower.SelectCircuit.switchFirst_iff.mpr ?_
  rintro ⟨l, op⟩ hz g hg a ⟨t, t'⟩ hp y hy hxy hpy
  dsimp only at hpy ⊢
  rcases sel_cases hg with ⟨x, rfl, rfl⟩ | ⟨x, s, hs, rfl, g₀, h₀, rfl⟩
  · obtain ⟨ht, ht'⟩ := List.of_mem_zip hp
    obtain ⟨i, rfl⟩ := mem_slot_attSel.mp ht
    obtain ⟨i', rfl⟩ := mem_blk_attSel.mp ht'
    rcases use_attQ hy hpy with ⟨s', hs', -, rfl⟩ | ⟨k, -, rfl⟩
    · exact absurd (time_le_last (siteTime_le_chSite hs') a) (not_le.mpr hxy)
    · obtain ⟨w, hw, hww, -, hxw, -⟩ := exists_slot (zf := zf) x i
      refine ⟨_, mem_plain (M := M) hw, ?_, time_lt_of_site hxw _ _,
        time_lt_placeholder _ _ _⟩
      change Sum.inl (mvQ D.basis x i) ∈ ((opAt w).map Sum.inl Sum.inl_injective).supp
      rw [mem_supp_inl, hww]
      exact List.mem_singleton_self _
  · obtain ⟨q, b, hqb, k, e⟩ := mem_zip_liftSel ((hS x hs.1 g₀ h₀).1 a) hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨s', hs', hbs', rfl⟩ := use_inl hy hpy
    have hss' : siteTime zf s < siteTime zf s' := by
      refine lt_of_le_of_ne (site_le_of_time hxy.le) fun e1 => ?_
      rw [eq_of_siteTime_eq e1] at hxy
      exact lt_irrefl _ hxy
    have hxs' : D.time x.1 < D.time (parent s') := hs.lt_iff.mp hss'
    obtain ⟨op₁, hop₁, hb⟩ := plain_data hs' hbs'
    obtain ⟨z, hz, hqz, hxz, hzy⟩ := CSSTower.SelectCircuit.switchFirst_iff.mp hW x hs.1 g₀ h₀ a
      (q, b) hqb (parent s', op₁) hop₁ hxs' hb
    obtain ⟨j, hj, hjw⟩ := (hS x hs.1 g₀ h₀).2.2.2 q (List.of_mem_zip hqb).1
    obtain ⟨w, hwp, hw, hww, hsw, -, -⟩ := nextUse_lift hs hj hjw k
    have hjz : D.time j ≤ D.time z.1 := (nextUse_eq_some_iff.mp hj).2.2 z hz hqz hxz
    have hws' : siteTime zf w < siteTime zf s' :=
      siteTime_lt_of_parent (by rw [hwp]; exact lt_of_le_of_lt hjz hzy)
    refine ⟨_, mem_plain (M := M) hw, ?_, time_lt_of_site hsw _ _, time_lt_of_site hws' _ _⟩
    change Sum.inl (Sum.inl q, k) ∈ ((opAt w).map Sum.inl Sum.inl_injective).supp
    rw [mem_supp_inl, hww]
    exact List.mem_singleton_self _

variable (C : CSSTower.Circuit Out)

/-- Every level of the tower is switched and has its switches first. -/
theorem isSwitched_switchFirst_towerSel :
    ∀ k, (towerSel C k).IsSwitched ∧ (towerSel C k).SwitchFirst
  | 0 => ⟨C.freshMeas.isSwitched_toSelect, C.freshMeas.switchFirst_toSelect⟩
  | k + 1 => ⟨isSwitched_ftN _ _ 2 (isSwitched_switchFirst_towerSel k).1,
      switchFirst_ftN _ _ 2 (isSwitched_switchFirst_towerSel k).1
        (isSwitched_switchFirst_towerSel k).2⟩

/-- **Every level of the tower has its switches before the later uses of its attempts.** -/
theorem switchFirst_towerSel (k : ℕ) : (towerSel C k).SwitchFirst :=
  (isSwitched_switchFirst_towerSel C k).2

end Compile

end AGP
