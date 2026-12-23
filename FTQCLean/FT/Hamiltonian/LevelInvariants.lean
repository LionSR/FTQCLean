/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicInjectTower

/-!
# The invariants of one level of a tower with injected magic states

The reduction of one level of a tower with an injection prefix (Gottesman, Section 13.2,
Lemma 14.5 and Lemma 15.7) needs causal flags and a causal decoder, distinct register qubits,
gates on prepared qubits only, plain waits as first locations on the register qubits, and a
program sorted by the ranks of the owners. The rank of the first locations plays no role; it is
only the towers whose magic states enter at the beginning that ask it to be minimal.

* `LateMagic.JPre`, `LateMagic.JGood`: the invariants of a level without and with the order of
  its program.
* `LateMagic.JGood.next_pre`: the unfilled next level satisfies the first.
* `MInj.JGood.toLate`: the invariants of `MInj.JGood` contain those of `LateMagic.JGood`.
-/

open Matrix Finset

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A) in
/-- **The invariants of a level that do not depend on the order of its program**: causal flags
and decoder, distinct register qubits, every Hadamard and phase gate on a register qubit or a
prepared one, the first location on every register qubit a plain wait, on no two the same. -/
structure JPre (lv : JLevel A R) : Prop where
  flags : ∀ κ κ' s, (∀ i, A.rk i < A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s
  ro : ∀ κ κ' ρ ρ' i, (∀ j, A.rk j < A.rk i → κ j = κ' j) →
    (∀ t, A.rk (lv.own t) ≤ A.rk i → ρ t = ρ' t) → lv.roK κ ρ i = lv.roK κ' ρ' i
  inj : Function.Injective lv.ι
  pf : ∀ κ, PrepFirstH (fun l => lv.hadK κ l || lv.phK κ l) (Set.range lv.ι) lv.B.prog
  first : ∀ r, FirstOn (lv.ι r) (lv.wl r) lv.B.prog
  wlf : ∀ κ r, lv.hadK κ (lv.wl r) = false ∧ lv.phK κ (lv.wl r) = false
  wlinj : Function.Injective lv.wl

variable (A) in
/-- **The invariants of a level**: those of `LateMagic.JPre`, and the program is sorted by the
ranks of the owners. (`MInj.JGood` without the minimal rank of the first locations.) -/
structure JGood (lv : JLevel A R) : Prop extends JPre A lv where
  sorted : lv.B.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1)

/-- The invariants of `MTower.IGood` hold on every register. -/
theorem JGood.igood {lv : JLevel A R} (hg : JGood A lv) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) : IGood A (lv.toI σ) :=
  ⟨hg.flags, hg.sorted, hg.ro, isDensity_embed hg.inj hσ⟩

section Next

variable {lv : JLevel A R}

omit [DecidableEq R] in
/-- The program with its waits outside the register turned into preparations is sorted. -/
theorem JGood.sorted_fP (hg : JGood A lv) :
    lv.fP.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1) := by
  have h1 : (lv.B.prog.map Prod.fst).Pairwise fun a b => A.rk (lv.own a) ≤ A.rk (lv.own b) :=
    List.pairwise_map.mpr hg.sorted
  rw [← map_fst_fixP lv.regT] at h1
  exact (List.pairwise_map (R := fun a b => A.rk (lv.own a) ≤ A.rk (lv.own b))
    (f := Prod.fst)).mp h1

/-- The unfilled next level keeps "prepared first". -/
theorem JGood.pf_next (hg : JGood A lv) (κ : A.C.L → Bool) :
    PrepFirstH (fun l => lv.next.hadK κ l || lv.next.phK κ l) (Set.range lv.next.ι)
      lv.next.B.prog := by
  have hS : PrepFirstS (Set.range lv.ι) lv.fP := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
  have h2 := prepFirstH_flatMap (fixT lv.B lv.regT).nodup
    (fun l => lv.hadK κ l || lv.phK κ l) lv.fP _ hS fun _ h => h
  refine PrepFirstH.append ?_ ?_
  · refine prepFirstH_map Sum.inl _ (PrepFirstH.of_prepFirst ?_ fun x _ q _ hh => ?_)
    · exact prepFirst_epre _ fun r => ⟨r, rfl⟩
    · rcases hh with hh | hh
  · refine prepFirstH_map Sum.inr _ ?_
    have e : (fun s => lv.next.hadK κ (Sum.inr s) || lv.next.phK κ (Sum.inr s)) =
        ftHad lv.fP (fun l => lv.hadK κ l || lv.phK κ l) :=
      funext fun s => ftHad_or lv.fP (lv.hadK κ) (lv.phK κ) s
    rw [e]
    refine h2.mono fun y hy => ?_
    obtain ⟨q, ⟨r, rfl⟩, hq⟩ := hy
    obtain ⟨b, i⟩ := y
    simp only at hq
    subst hq
    by_cases hi : i = 2
    · subst hi
      exact Or.inl ⟨r, rfl⟩
    · exact Or.inr (prepSet_map _ (mem_prepSet_epre (fun r => dB (fixT lv.B lv.regT) (lv.ι r))
        r i hi))

/-- **The unfilled next level keeps the invariants that do not depend on the order.** -/
theorem JGood.next_pre (hg : JGood A lv) : JPre A lv.next where
  flags κ κ' s h := by
    rcases s with x | s
    · exact ⟨rfl, rfl⟩
    · have h' := hg.flags κ κ' (owner lv.fP s) h
      exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩
  ro κ κ' ρ ρ' i hκ hρ := by
    refine hg.ro _ _ _ _ i hκ fun t ht => ?_
    refine decRecS_causal (fixT lv.B lv.regT).nodup (fun l => A.rk (lv.own l)) hg.sorted_fP _ _
      t (fun l hl => hg.flags κ κ' l fun j hj => hκ j ?_) fun s hs =>
        hρ (Sum.inr s) (le_trans hs ht)
    exact lt_of_lt_of_le hj (le_trans hl ht)
  inj := injQ_injective hg.inj
  pf := hg.pf_next
  first r := by
    have := ((firstOn_epre (dB_injective (C := fixT lv.B lv.regT) hg.inj) r).map
      (Sum.inl (β := (sft (fixT lv.B lv.regT)).L))).append
      ((sft (fixT lv.B lv.regT)).prog.map fun x => (Sum.inr x.1, x.2))
    exact this
  wlf _ _ := ⟨rfl, rfl⟩
  wlinj r r' h := by
    have := Sum.inl_injective h
    exact congrArg Prod.fst this

end Next

end LateMagic

/-- **The rank of the first locations is an extra condition**: the invariants of `MInj.JGood`
contain those of `LateMagic.JGood`. -/
theorem MInj.JGood.toLate {Out : Type} {A : MTower.FCircuit Out} {R : Type} {lv : MInj.JLevel A R}
    (hg : MInj.JGood A lv) : LateMagic.JGood A lv where
  flags := hg.flags
  ro := hg.ro
  inj := hg.inj
  pf := hg.pf
  first := hg.first
  wlf := hg.wlf
  wlinj := hg.wlinj
  sorted := hg.sorted
