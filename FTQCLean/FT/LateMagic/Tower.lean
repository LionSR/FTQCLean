/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivTower

/-!
# The scheduled tower with magic states that enter when they are needed

The tower of `QHam.jlevelW` asks the first location of every magic qubit to have minimal rank
(`MInj.MagicIn.minr`), and lists the level `0` one location per time step. Here the magic
register of a circuit with feed-forward needs no rank condition; the circuit is scheduled by
its own ranks (`LateMagic.MagicIn.sched`), and at every level the encoder of a register qubit
occupies the first `18` steps of the window of the first location on that qubit (Gottesman,
Section 13.2, Section 14.3, Definition 15.2 and Theorem 15.5, p. 309).

The levels are those of the library, `MInj.JLevel` with `MInj.JLevel.next` and
`MInj.JLevel.fillW`; only the schedule and the invariants are new.

* `LateMagic.MagicIn`: the magic register, without rank condition, of a scheduled circuit.
* `LateMagic.JPre`, `LateMagic.JGood`: the invariants of a level without and with the order of
  its program; the unfilled next level satisfies the first, a filled level the second.
* `MInj.JLevel.linjTime`, `MInj.JLevel.lnextW`: the schedule with windows of `468` steps.
* `LateMagic.jlevelW`, `LateMagic.jtimeW`, `LateMagic.jbadToW`, `LateMagic.jpushW`.
* `LateMagic.jlevelW_invariants`, `LateMagic.card_jlevelW_le`: the level `n` is good,
  scheduled, full, and has at most `(468 · fillJ) ^ n` locations per location of the level `0`,
  the circuit with its waiting steps.
-/

open Matrix Finset

namespace MInj.JLevel

open CSSTower HTower STower ATower MTower MInj QCoh QHam

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The schedule of the next level with late encoders**: the window of the step `j` is the
steps `468 j`, …, `468 j + 467`; its first `18` steps hold the encoders of the register qubits
whose first location is at the step `j`, the others the simulation of the step. -/
def linjTime (lv : JLevel A R) (τ : lv.B.L → ℕ) : lv.next.B.L → ℕ :=
  Sum.elim (fun x : R × Fin 18 => τ (lv.wl x.1) * 468 + x.2.val)
    fun s : (sft (fixT lv.B lv.regT)).L =>
      sftTime (fixT lv.B lv.regT) τ s + 18 * τ (owner lv.fP s) + 18

/-- **The next level with late encoders and its waiting steps as locations.** -/
noncomputable def lnextW (lv : JLevel A R) (τ : lv.B.L → ℕ) : JLevel A R :=
  lv.next.fillW (lv.linjTime τ)

end MInj.JLevel

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A R) in
/-- **The magic register of a scheduled circuit with feed-forward**: injective qubits `ι`, never
prepared, whose first locations `wl` are plain waits; every Hadamard and phase gate acts on a
magic qubit or on a prepared qubit; two locations on a common qubit have different ranks, in the
order of the program. No rank is asked of the first locations. -/
structure MagicIn where
  /-- The magic qubits. -/
  ι : R → A.C.Q
  /-- The first location on every magic qubit. -/
  wl : R → A.C.L
  inj : Function.Injective ι
  pf : ∀ κ, PrepFirstH (fun l => A.had κ l || A.ph κ l) (Set.range ι) A.C.prog
  first : ∀ r, FirstOn (ι r) (wl r) A.C.prog
  wlf : ∀ κ r, A.had κ (wl r) = false ∧ A.ph κ (wl r) = false
  wlinj : Function.Injective wl
  sched : IsSched A.C.prog A.rk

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

/-- The level `0`: the circuit; its logical record is its record. -/
def jlevel0 (M : MagicIn A R) : JLevel A R where
  B := reflag A.C A.C.had A.C.ph id
  hadK := A.had
  phK := A.ph
  roK _ r := r
  own l := l
  ι := M.ι
  wl := M.wl

omit [Fintype R] [DecidableEq R] in
theorem jgood_level0 (M : MagicIn A R) : JGood A (jlevel0 M) where
  flags κ κ' s h := A.causal.flags κ κ' s h
  sorted := A.causal.sorted
  ro _ _ _ _ i _ h := h i le_rfl
  inj := M.inj
  pf := M.pf
  first := M.first
  wlf := M.wlf
  wlinj := M.wlinj

section Next

variable {lv : JLevel A R} {τ : lv.B.L → ℕ}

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

omit [Fintype R] [DecidableEq R] in
/-- **A level filled with waits is good** if the level satisfies the order-free invariants,
along a schedule whose time steps are monotone in the rank of the owners. -/
theorem jgood_fillW (hg : JPre A lv) (hτ : IsSched lv.B.prog τ)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l') :
    JGood A (lv.fillW τ) where
  flags κ κ' s h := by
    rcases s with l | c
    · exact hg.flags κ κ' l h
    · exact ⟨rfl, rfl⟩
  sorted := (sorted_wprog lv.B.prog τ).imp fun {x y} h =>
    not_lt.mp fun h' => (not_lt.mpr h) (wtime_lt_of_rk_lt hrk _ _ h')
  ro κ κ' ρ ρ' i hκ hρ := hg.ro κ κ' _ _ i hκ fun t ht => hρ (Sum.inl t) ht
  inj := hg.inj
  pf κ := by
    have e : (fun l => (lv.fillW τ).hadK κ l || (lv.fillW τ).phK κ l) =
        Sum.elim (fun l => lv.hadK κ l || lv.phK κ l) fun _ => false := by
      funext x
      rcases x with l | c <;> rfl
    rw [e]
    exact prepFirstH_wprog_of hτ (hg.pf κ)
  first r := firstOn_wprog hτ (hg.first r)
  wlf κ r := hg.wlf κ r
  wlinj := Sum.inl_injective.comp hg.wlinj

/-- **The step of an encoder location**: the step `k` of the window of the first location on its
register qubit. -/
theorem linjTime_inl (r : R) (k : Fin 18) :
    lv.linjTime τ (Sum.inl (r, k)) = 468 * τ (lv.wl r) + k.val := by
  change τ (lv.wl r) * 468 + k.val = _
  rw [Nat.mul_comm]

/-- **The step of a simulated location**: its step in the simulation, which lies in the steps
`450 j`, …, `450 j + 449` for the step `j` of its owner, shifted by `18` steps per window. -/
theorem linjTime_inr (s : (sft (fixT lv.B lv.regT)).L) :
    lv.linjTime τ (Sum.inr s) =
        sftTime (fixT lv.B lv.regT) τ s + 18 * τ (owner lv.fP s) + 18 ∧
      450 * τ (owner lv.fP s) ≤ sftTime (fixT lv.B lv.regT) τ s ∧
      sftTime (fixT lv.B lv.regT) τ s < 450 * τ (owner lv.fP s) + 450 := by
  have hw := sftTime_window_owner (fixT lv.B lv.regT) τ s
  rw [Nat.mul_comm] at hw
  exact ⟨rfl, hw⟩

/-- Two simulated locations are performed in the same order in the next level as in the
simulation. -/
theorem linjTime_inr_lt_inr {s s' : (sft (fixT lv.B lv.regT)).L} :
    lv.linjTime τ (Sum.inr s) < lv.linjTime τ (Sum.inr s') ↔
      sftTime (fixT lv.B lv.regT) τ s < sftTime (fixT lv.B lv.regT) τ s' := by
  obtain ⟨e, h1, h2⟩ := linjTime_inr (lv := lv) (τ := τ) s
  obtain ⟨e', h1', h2'⟩ := linjTime_inr (lv := lv) (τ := τ) s'
  constructor <;> intro h <;> omega

/-- **The rank of the owner is monotone in the time step** in the next level, if it is in the
level. -/
theorem linjTime_lt_of_rk_lt
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l')
    (x y : lv.next.B.L) (h : A.rk (lv.next.own x) < A.rk (lv.next.own y)) :
    lv.linjTime τ x < lv.linjTime τ y := by
  rcases x with ⟨r, k⟩ | s <;> rcases y with ⟨r', k'⟩ | s'
  · have h1 : τ (lv.wl r) < τ (lv.wl r') := hrk _ _ h
    rw [linjTime_inl, linjTime_inl]
    omega
  · have h1 : τ (lv.wl r) < τ (owner lv.fP s') := hrk _ _ h
    obtain ⟨e, h2, -⟩ := linjTime_inr (lv := lv) (τ := τ) s'
    rw [linjTime_inl, e]
    omega
  · have h1 : τ (owner lv.fP s) < τ (lv.wl r') := hrk _ _ h
    obtain ⟨e, -, h2⟩ := linjTime_inr (lv := lv) (τ := τ) s
    rw [linjTime_inl, e]
    omega
  · have h1 : τ (owner lv.fP s) < τ (owner lv.fP s') := hrk _ _ h
    obtain ⟨e, -, h2⟩ := linjTime_inr (lv := lv) (τ := τ) s
    obtain ⟨e', h3, -⟩ := linjTime_inr (lv := lv) (τ := τ) s'
    rw [e, e']
    omega

/-- **An encoder location precedes the simulation locations sharing a qubit with it**: the
simulation acts on a register block only from the window of the first location on its qubit,
after the encoders of that window. -/
theorem linjTime_enc_lt (hg : JGood A lv) (hτ : IsSched lv.B.prog τ)
    {a : (R × Fin 18) × CSSTower.Op (sft (fixT lv.B lv.regT)).Q}
    (ha : a ∈ (injPre (fixT lv.B lv.regT) lv.ι).prog)
    {z : (sft (fixT lv.B lv.regT)).L × CSSTower.Op (sft (fixT lv.B lv.regT)).Q}
    (hz : z ∈ (sft (fixT lv.B lv.regT)).prog) {qb : (sft (fixT lv.B lv.regT)).Q}
    (hq : qb ∈ opSupp a.2) (hq' : qb ∈ opSupp z.2) :
    lv.linjTime τ (Sum.inl a.1) < lv.linjTime τ (Sum.inr z.1) := by
  obtain ⟨r, x, -, rfl⟩ := mem_epre_prog ha
  have hb := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq)
  obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp hz
  have hB := blkQ_of_mem_blockProg hzy hq'
  rw [hb] at hB
  have hy1 : τ (lv.wl r) ≤ τ y.1 := by
    rcases hB with ⟨a, ha, he⟩ | ⟨c, he⟩ | ⟨k, h, c, -, he⟩
    · have he' : lv.ι r = a := Sum.inl_injective he
      subst he'
      exact le_of_firstOn (isSched_fixP lv.regT hτ)
        (firstOn_fixP (lv.mem_regT r) (hg.first r)) hy ((mem_opSupp_iff_mem_supp _ _).mpr ha)
    · simp [gb] at he
    · simp [eb] at he
  have hw := sftTime_window (fixT lv.B lv.regT) τ hy hzy
  rw [Nat.mul_comm] at hw
  obtain ⟨e, h1, h2⟩ := linjTime_inr (lv := lv) (τ := τ) z.1
  have hk := x.1.isLt
  rw [linjTime_inl, e]
  omega

/-- **The next level is scheduled** if the level is: an encoder location precedes, in its
window, the simulation of the first location on its register qubit. -/
theorem isSched_lnext (hg : JGood A lv) (hτ : IsSched lv.B.prog τ) :
    IsSched lv.next.B.prog (lv.linjTime τ) := by
  have hS := isSched_sftTime (fixT lv.B lv.regT) τ (isSched_fixP lv.regT hτ)
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr ?_
    change ((Finset.univ : Finset R).toList.flatMap (eblock _)).Pairwise _
    refine List.pairwise_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · refine List.pairwise_map.mpr (List.pairwise_map.mpr
        (encProg_pairwise_lt.imp fun {x y} hxy _ => ?_))
      have : x.1.val < y.1.val := hxy
      change lv.linjTime τ (Sum.inl (r, x.1)) < lv.linjTime τ (Sum.inl (r, y.1))
      rw [linjTime_inl, linjTime_inl]
      omega
    · refine (Finset.nodup_toList _).imp fun {r r'} hne a ha b hb hd => ?_
      exfalso
      obtain ⟨qb, hq, hq'⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨x, -, rfl⟩ := mem_eblock ha
      obtain ⟨y, -, rfl⟩ := mem_eblock hb
      have h1 := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq)
      have h2 := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq')
      exact hne (hg.inj (Sum.inl_injective (h1.symm.trans h2)))
  · exact List.pairwise_map.mpr (hS.imp fun h hd => linjTime_inr_lt_inr.mpr (h hd))
  · intro a ha b hb hd
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨qb, hq, hq'⟩ := Finset.not_disjoint_iff.mp hd
    exact linjTime_enc_lt hg hτ ha' hb' hq hq'

/-- **No qubit of the next level waits long**: a qubit of a location of the next level that is
acted on later is acted on within `936` steps. -/
theorem exists_lnext_lt_linjTime (hg : JGood A lv) (hτ : IsSched lv.B.prog τ)
    (hfull : IsFull lv.B.prog τ) :
    ∀ z ∈ lv.next.B.prog, ∀ y₁ ∈ lv.next.B.prog, ∀ qb ∈ opSupp z.2, qb ∈ opSupp y₁.2 →
      lv.linjTime τ z.1 < lv.linjTime τ y₁.1 → ∃ y ∈ lv.next.B.prog, qb ∈ opSupp y.2 ∧
        lv.linjTime τ z.1 < lv.linjTime τ y.1 ∧
          lv.linjTime τ y.1 < lv.linjTime τ z.1 + 936 := by
  intro z hz y₁ hy₁ qb hq hq₁ hlt
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    obtain ⟨r, x, -, rfl⟩ := mem_epre_prog ha
    have hb := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq)
    have hy0 : (lv.wl r, CSSTower.Op.wait (lv.ι r)) ∈ lv.fP := by
      have hf : FirstOn (lv.ι r) (lv.wl r) lv.fP := firstOn_fixP (lv.mem_regT r) (hg.first r)
      obtain ⟨P1, P2, he, -⟩ := hf
      rw [he]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨g, hgq⟩ := exists_gadOp_inl (Lk := Lnk lv.fP) (lv.wl r)
      (op := CSSTower.Op.wait (lv.ι r)) (a := lv.ι r) (by simp [Op.supp]) qb.2
    have hw : (gs lv.fP (lv.wl r) g, gadOp (lv.wl r) (CSSTower.Op.wait (lv.ι r)) g) ∈
        blockProg lv.fP (lv.wl r, CSSTower.Op.wait (lv.ι r)) :=
      List.mem_append_left _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
    have hwin := sftTime_window (fixT lv.B lv.regT) τ hy0 hw
    dsimp only at hwin
    rw [Nat.mul_comm] at hwin
    obtain ⟨e, h1, h2⟩ := linjTime_inr (lv := lv) (τ := τ) (gs lv.fP (lv.wl r) g)
    have hk := x.1.isLt
    refine ⟨(Sum.inr (gs lv.fP (lv.wl r) g), gadOp (lv.wl r) (CSSTower.Op.wait (lv.ι r)) g),
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨_, hy0, hw⟩, rfl⟩),
      ?_, ?_, ?_⟩
    · have he : qb = (Sum.inl (lv.ι r), qb.2) := Prod.ext hb rfl
      rw [he]
      exact hgq
    · change lv.linjTime τ (Sum.inl (r, x.1)) < lv.linjTime τ (Sum.inr (gs lv.fP (lv.wl r) g))
      rw [linjTime_inl, e]
      omega
    · change lv.linjTime τ (Sum.inr (gs lv.fP (lv.wl r) g)) <
        lv.linjTime τ (Sum.inl (r, x.1)) + 936
      rw [linjTime_inl, e]
      omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp hy₁ with hy₁ | hy₁
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy₁
      exact absurd hlt (not_lt.mpr (linjTime_enc_lt hg hτ ha hb hq₁ hq).le)
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hy₁
      obtain ⟨y, hy, hqy, h1, h2⟩ := exists_next_lt (fixT lv.B lv.regT) τ
        (isSched_fixP lv.regT hτ) (isFull_fixP lv.regT hfull) hb hb' hq hq₁
        (linjTime_inr_lt_inr.mp hlt)
      refine ⟨(Sum.inr y.1, y.2), List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), hqy,
        linjTime_inr_lt_inr.mpr h1, ?_⟩
      obtain ⟨e, h3, h4⟩ := linjTime_inr (lv := lv) (τ := τ) b.1
      obtain ⟨e', h5, h6⟩ := linjTime_inr (lv := lv) (τ := τ) y.1
      change lv.linjTime τ (Sum.inr y.1) < lv.linjTime τ (Sum.inr b.1) + 936
      rw [e, e']
      omega

/-- **The size of the next level**: at most `468` locations per location of the level, the `18`
locations of the encoder of every register qubit and at most `450` of the simulation. -/
theorem card_next_le (hg : JGood A lv) :
    Fintype.card lv.next.B.L ≤ 468 * Fintype.card lv.B.L := by
  have h1 : Fintype.card R ≤ Fintype.card lv.B.L := Fintype.card_le_of_injective _ hg.wlinj
  have h2 : Fintype.card (sft (fixT lv.B lv.regT)).L ≤ 450 * Fintype.card lv.B.L :=
    card_sft_le (fixT lv.B lv.regT)
  have h3 : Fintype.card lv.next.B.L =
      Fintype.card (R × Fin 18) + Fintype.card (sft (fixT lv.B lv.regT)).L :=
    Fintype.card_sum
  rw [h3, Fintype.card_prod, Fintype.card_fin]
  omega

end Next

/-- The tower with its schedules: the level `0` is the circuit along its own ranks. -/
noncomputable def jtowerW (M : MagicIn A R) : ℕ → TLev A R
  | 0 => ⟨(jlevel0 M).fillW A.rk, wtime (jlevel0 M).B.prog A.rk⟩
  | k + 1 => ⟨(jtowerW M k).lv.lnextW (jtowerW M k).time,
      wtime (jtowerW M k).lv.next.B.prog ((jtowerW M k).lv.linjTime (jtowerW M k).time)⟩

/-- **The tower with magic states injected when they are needed, scheduled and filled with
waits**: its level `n`. -/
noncomputable def jlevelW (M : MagicIn A R) (n : ℕ) : JLevel A R :=
  (jtowerW M n).lv

/-- The schedule of the level `n`. -/
noncomputable def jtimeW (M : MagicIn A R) (n : ℕ) : (jlevelW M n).B.L → ℕ :=
  (jtowerW M n).time

/-- The level `0` is the circuit with its waiting steps. -/
theorem jlevelW_zero (M : MagicIn A R) : jlevelW M 0 = (jlevel0 M).fillW A.rk :=
  rfl

theorem jlevelW_succ (M : MagicIn A R) (n : ℕ) :
    jlevelW M (n + 1) = (jlevelW M n).lnextW (jtimeW M n) :=
  rfl

/-- The level `0` contains the locations of the circuit. -/
theorem card_le_card_jlevelW_zero (M : MagicIn A R) :
    Fintype.card A.C.L ≤ Fintype.card (jlevelW M 0).B.L :=
  Fintype.card_le_of_injective (Sum.inl : A.C.L → (wfill (jlevel0 M).B A.rk).L)
    Sum.inl_injective

/-- **The invariants of the level `n`**: it is good, scheduled, and the rank of the owner is
monotone in the time step. -/
theorem jlevelW_invariants (M : MagicIn A R) (n : ℕ) :
    JGood A (jlevelW M n) ∧ IsSched (jlevelW M n).B.prog (jtimeW M n) ∧
      ∀ l l', A.rk ((jlevelW M n).own l) < A.rk ((jlevelW M n).own l') →
        jtimeW M n l < jtimeW M n l' := by
  induction n with
  | zero =>
    have hτ : IsSched (jlevel0 M).B.prog A.rk := M.sched
    have hrk : ∀ l l' : (jlevel0 M).B.L,
        A.rk ((jlevel0 M).own l) < A.rk ((jlevel0 M).own l') → A.rk l < A.rk l' :=
      fun _ _ h => h
    exact ⟨jgood_fillW (jgood_level0 M).toJPre hτ hrk, isSched_wprog hτ,
      wtime_lt_of_rk_lt hrk⟩
  | succ n ih =>
    obtain ⟨hg, hτ, hrk⟩ := ih
    have hτ' := isSched_lnext hg hτ
    have hrk' := linjTime_lt_of_rk_lt hrk
    exact ⟨jgood_fillW hg.next_pre hτ' hrk', isSched_wprog hτ', wtime_lt_of_rk_lt hrk'⟩

/-- **The levels are good.** -/
theorem jgood_levelW (M : MagicIn A R) (n : ℕ) : JGood A (jlevelW M n) :=
  (jlevelW_invariants M n).1

/-- **The next level is scheduled before its waits are added.** -/
theorem isSched_linjTime (M : MagicIn A R) (n : ℕ) :
    IsSched (jlevelW M n).next.B.prog ((jlevelW M n).linjTime (jtimeW M n)) :=
  isSched_lnext (jlevelW_invariants M n).1 (jlevelW_invariants M n).2.1

/-- **The levels are scheduled.** -/
theorem isSched_jtimeW (M : MagicIn A R) (n : ℕ) :
    IsSched (jlevelW M n).B.prog (jtimeW M n) :=
  (jlevelW_invariants M n).2.1

/-- **Every waiting step is a location.** -/
theorem isFull_jtimeW (M : MagicIn A R) (n : ℕ) : IsFull (jlevelW M n).B.prog (jtimeW M n) := by
  cases n
  · exact isFull_wprog _ _
  · exact isFull_wprog _ _

/-- **A location is scheduled after the locations of smaller rank.** -/
theorem rank_jtimeW (M : MagicIn A R) (n : ℕ) (l l' : (jlevelW M n).B.L)
    (h : A.rk ((jlevelW M n).own l) < A.rk ((jlevelW M n).own l')) :
    jtimeW M n l < jtimeW M n l' :=
  (jlevelW_invariants M n).2.2 l l' h

open scoped Classical in
/-- **No qubit waits long**: at most `QHam.fillJ` locations of the next level with its waits
are attributed to one location of the next level. -/
theorem card_fibre_lnextW_le (M : MagicIn A R) (n : ℕ) (s : (jlevelW M n).next.B.L) :
    #{x : (jlevelW M (n + 1)).B.L |
      wattr (jlevelW M n).next.B.prog ((jlevelW M n).linjTime (jtimeW M n)) x = s} ≤ fillJ := by
  obtain ⟨hg, hτ, -⟩ := jlevelW_invariants M n
  convert (card_wattr_fibre_le_of_gap (jlevelW M n).next.B.nodup (jlevelW M n).next.B.complete
    936 (exists_lnext_lt_linjTime hg hτ (isFull_jtimeW M n)) s).trans
      (show 2 * 936 + 1 ≤ fillJ by norm_num [fillJ]) using 1
  exact card_bij (fun a _ => a) (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => h) fun b hb => ⟨b, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩

/-- **The size of the levels**: the level `n` has at most `(468 · fillJ) ^ n` locations per
location of the circuit with its waiting steps. -/
theorem card_jlevelW_le (M : MagicIn A R) (n : ℕ) :
    Fintype.card (jlevelW M n).B.L ≤
      (468 * fillJ) ^ n * Fintype.card (wfill A.C A.rk).L := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_of_eq rfl
  | succ n ih =>
    have h1 : Fintype.card (jlevelW M (n + 1)).B.L ≤
        fillJ * Fintype.card (jlevelW M n).next.B.L := by
      classical
      have h := card_eq_sum_card_fiberwise (s := (univ : Finset (jlevelW M (n + 1)).B.L))
        (t := univ) (f := fun x : (jlevelW M (n + 1)).B.L =>
          wattr (jlevelW M n).next.B.prog ((jlevelW M n).linjTime (jtimeW M n)) x)
        fun _ _ => mem_univ _
      rw [card_univ] at h
      rw [h]
      calc _ ≤ ∑ _s : (jlevelW M n).next.B.L, fillJ :=
            sum_le_sum fun s _ => by convert card_fibre_lnextW_le M n s
        _ = fillJ * Fintype.card (jlevelW M n).next.B.L := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    have h2 := card_next_le (jgood_levelW M n)
    calc _ ≤ fillJ * (468 * ((468 * fillJ) ^ n * Fintype.card (wfill A.C A.rk).L)) :=
          h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ ih)))
      _ = (468 * fillJ) ^ (n + 1) * Fintype.card (wfill A.C A.rk).L := by ring

/-- **The bad locations of a level** for a set `Φ` of faulty locations of the next level with
its waits (as `QHam.jbadW`). -/
noncomputable def jbadW (lv : JLevel A R) (τ : lv.B.L → ℕ) (Φ : Finset (lv.lnextW τ).B.L) :
    Finset lv.B.L :=
  jbad lv (Φ.image (wattr lv.next.B.prog (lv.linjTime τ)))

/-- **The bad locations of the circuit** for a set of faulty locations of the level `n`. -/
noncomputable def jbadToW (M : MagicIn A R) :
    (n : ℕ) → Finset (jlevelW M n).B.L → Finset (jlevel0 M).B.L
  | 0, Φ => Φ.image (wattr (jlevel0 M).B.prog A.rk)
  | n + 1, Φ => jbadToW M n (jbadW (jlevelW M n) (jtimeW M n) Φ)

variable {E : Type*} [AddCommMonoid E]

/-- **The fault-path operators of the level `n`, grouped by their bad set in the circuit.** -/
noncomputable def jpushW (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (Ω : Finset (jlevel0 M).B.L) : E :=
  ∑ Φ with jbadToW M n Φ = Ω, Wt Φ

theorem sum_jpushW (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (P : Finset (jlevel0 M).B.L → Prop) [DecidablePred P] :
    ∑ Ω with P Ω, jpushW M n Wt Ω = ∑ Φ with P (jbadToW M n Φ), Wt Φ := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => P (jbadToW M n Φ))
    (t := univ.filter P) (g := jbadToW M n) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [jpushW, filter_filter]
  refine sum_congr (ext fun Φ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩

end LateMagic
