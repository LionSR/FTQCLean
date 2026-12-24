/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicRates
import FTQCLean.FT.Hamiltonian.WaitSchedule

/-!
# The tower with injected magic states, scheduled, with its waiting steps as locations

The tower `MInj.jlevel` injects a register of raw magic states at every level and has no
schedule: a qubit that waits is coupled to the bath only where the circuit has a wait location.
This file builds the same tower with a schedule constructed at every level and with a wait
location on every qubit at every step between its first and its last location, as
`QHam.towerW` does for Clifford circuits.

* The level `0` is the circuit along a schedule that comes with the magic register
  (`QHam.SReg`), filled with waits. A register `MInj.MagicIn`, whose first locations have minimal
  rank, comes with the schedule of one location per time step.
* The next level of a scheduled level is the encoders of the register followed by the
  fault-tolerant simulation of the level. The step `j` becomes the window of the steps `468 j`, …,
  `468 j + 467`: the encoders of the register qubits whose first location is at the step `j` in
  its first `18` steps, then the simulation of the step. It is then filled with waits. So a magic
  state enters every level only when it is needed.

A wait is owned by the logical location owning a location of the latest step at or before its
own that has a location, so that the rank of the owner is a monotone function of the time step,
as a Hamiltonian model with feed-forward (`QHam.FFHamModel`) requires.

## Main definitions

* `QHam.SReg`: a magic register with a schedule of the circuit; `QHam.SMagic`: the types of magic
  registers that come with one.
* `MInj.JLevel.fillW`, `MInj.JLevel.nextW`: a level filled with waits, the next level.
* `QHam.jlevelW M n`, `QHam.jtimeW M n`: the level `n` and its schedule.
* `QHam.jbadToW M n Φ`: the bad locations of the circuit for the faults `Φ` of the level `n`.
* `QHam.jpushW`: the fault-path operators of a level grouped by their bad set.

## Main statements

* `QHam.SMagic.jgood_levelW`, `QHam.jgood_levelW`, `QHam.isSched_injTime`, `QHam.isSched_jtimeW`,
  `QHam.isFull_jtimeW`, `QHam.rank_jtimeW`: the invariants of the levels.
* `QHam.card_fibre_nextW_le`: at most `QHam.fillJ` locations are attributed to one location.
* `QHam.card_jlevelW_le`: the size of the level `n`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (magic-state injection), Section 14.3 (concatenation), Definition 15.2 (p. 308) and
Theorem 15.5 (p. 309): every qubit of the computer is in a location at every time step.
-/

open Matrix Finset

namespace MInj.JLevel

open CSSTower HTower STower ATower MTower MInj QCoh QHam

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **A level filled with waits** along a schedule `τ`: a wait on every alive qubit at every
step without a location on it. The waits carry no flag and are ignored by the decoder; a wait is
owned by the owner of a location of the latest step at or before its own that has a location. -/
noncomputable def fillW (lv : JLevel A R) (τ : lv.B.L → ℕ) : JLevel A R where
  B := wfill lv.B τ
  hadK κ := Sum.elim (lv.hadK κ) fun _ => false
  phK κ := Sum.elim (lv.phK κ) fun _ => false
  roK κ ρ := lv.roK κ fun l => ρ (Sum.inl l)
  own := Sum.elim lv.own fun c : WCell lv.B.prog τ =>
    lv.own (lastLoc τ c.val.1 (wprev lv.B.prog τ c))
  ι := lv.ι
  wl r := Sum.inl (lv.wl r)

/-- **The schedule of the next level**: the window of the step `j` is the steps `468 j`, …,
`468 j + 467`; its first `18` steps hold the encoders of the register qubits whose first location
is at the step `j`, the others the simulation of the step. -/
def injTime (lv : JLevel A R) (τ : lv.B.L → ℕ) : lv.next.B.L → ℕ :=
  Sum.elim (fun x : R × Fin 18 => τ (lv.wl x.1) * 468 + x.2.val)
    fun s : (sft (fixT lv.B lv.regT)).L =>
      sftTime (fixT lv.B lv.regT) τ s + 18 * τ (owner lv.fP s) + 18

/-- **The next level with its waiting steps as locations.** -/
noncomputable def nextW (lv : JLevel A R) (τ : lv.B.L → ℕ) : JLevel A R :=
  lv.next.fillW (lv.injTime τ)

/-- The circuit of a logical record of a level filled with waits is the circuit of the record
filled with waits. -/
theorem slice_fillW (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ : A.C.L → Bool) :
    ((lv.fillW τ).toI σ).slice κ = wfill ((lv.toI σ).slice κ) τ :=
  rfl

end MInj.JLevel

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A R) in
/-- **The magic register of a scheduled circuit with feed-forward**: injective qubits `ι`, never
prepared, whose first locations `wl` are plain waits; every Hadamard and phase gate acts on a
magic qubit or on a prepared qubit; two locations on a common qubit are performed at different
steps, in the order of the program, and the locations of larger rank are performed later. No rank
is asked of the first locations. -/
structure SReg where
  /-- The magic qubits. -/
  ι : R → A.C.Q
  /-- The first location on every magic qubit. -/
  wl : R → A.C.L
  inj : Function.Injective ι
  pf : ∀ κ, PrepFirstH (fun l => A.had κ l || A.ph κ l) (Set.range ι) A.C.prog
  first : ∀ r, FirstOn (ι r) (wl r) A.C.prog
  wlf : ∀ κ r, A.had κ (wl r) = false ∧ A.ph κ (wl r) = false
  wlinj : Function.Injective wl
  /-- The time step of every location. -/
  time : A.C.L → ℕ
  sched : IsSched A.C.prog time
  rank : ∀ l l', A.rk l < A.rk l' → time l < time l'

/-- **The types of magic registers of the circuit `A` that come with a schedule.** The tower and
its theorems are stated for all of them. -/
class SMagic (𝓜 : Type) {Out : outParam Type} (A : outParam (FCircuit Out))
    (R : outParam Type) where
  /-- The register with its schedule. -/
  reg : 𝓜 → SReg A R

instance : SMagic (SReg A R) A R := ⟨fun S => S⟩

/-- In the schedule with one location per time step, the locations of larger rank are performed
later. -/
theorem rank_seqTime (A : FCircuit Out) (l l' : A.C.L) (h : A.rk l < A.rk l') :
    seqTime A.C l < seqTime A.C l' := by
  have hs := A.causal.sorted
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with hlt | he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (A.C.complete l)
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp (A.C.complete l')
    have h2 := List.pairwise_iff_getElem.mp hs _ _ (seqTime_lt _ x'.1) (seqTime_lt _ x.1) hlt
    rw [getElem_seqTime _ hx', getElem_seqTime _ hx] at h2
    exact absurd h (not_lt.mpr h2)
  · have he' : l' = l := (List.idxOf_inj (A.C.complete l')).mp he
    rw [he'] at h
    exact lt_irrefl _ h

/-- A magic register whose first locations have minimal rank comes with the schedule of one
location per time step. -/
instance : SMagic (MInj.MagicIn A R) A R where
  reg M :=
    { ι := M.ι, wl := M.wl, inj := M.inj, pf := M.pf, first := M.first, wlf := M.wlf
      wlinj := M.wlinj, time := seqTime A.C, sched := isSched_seqTime A.C, rank := rank_seqTime A }

section Towers

variable {𝓜 : Type} [SMagic 𝓜 A R]

/-- The level `0`: the circuit; its logical record is its record. -/
def jlev0 (M : 𝓜) : JLevel A R where
  B := reflag A.C A.C.had A.C.ph id
  hadK := A.had
  phK := A.ph
  roK _ r := r
  own l := l
  ι := (SMagic.reg M).ι
  wl := (SMagic.reg M).wl

/-- The schedule of the level `0`. -/
def jtime0 (M : 𝓜) : (jlev0 M).B.L → ℕ := (SMagic.reg M).time

omit [Fintype R] [DecidableEq R] in
theorem jgood_lev0 (M : 𝓜) : LateMagic.JGood A (jlev0 M) where
  flags κ κ' s h := A.causal.flags κ κ' s h
  sorted := A.causal.sorted
  ro _ _ _ _ i _ h := h i le_rfl
  inj := (SMagic.reg M).inj
  pf := (SMagic.reg M).pf
  first := (SMagic.reg M).first
  wlf := (SMagic.reg M).wlf
  wlinj := (SMagic.reg M).wlinj

omit [Fintype R] [DecidableEq R] in
/-- The level `0` is scheduled. -/
theorem isSched_jtime0 (M : 𝓜) : IsSched (jlev0 M).B.prog (jtime0 M) :=
  (SMagic.reg M).sched

/-- The tower with its schedules. -/
noncomputable def jtowerW (M : 𝓜) : ℕ → (lv : JLevel A R) × (lv.B.L → ℕ)
  | 0 => ⟨(jlev0 M).fillW (jtime0 M), wtime (jlev0 M).B.prog (jtime0 M)⟩
  | k + 1 => ⟨(jtowerW M k).1.nextW (jtowerW M k).2,
      wtime (jtowerW M k).1.next.B.prog ((jtowerW M k).1.injTime (jtowerW M k).2)⟩

/-- **The tower with injected magic states, scheduled and filled with waits**: its level `n`. -/
noncomputable def jlevelW (M : 𝓜) (n : ℕ) : JLevel A R :=
  (jtowerW M n).1

/-- The schedule of the level `n`. -/
noncomputable def jtimeW (M : 𝓜) (n : ℕ) : (jlevelW M n).B.L → ℕ :=
  (jtowerW M n).2

/-- **The bad locations of a level** for a set `Φ` of faulty locations of the next level with
its waits: the bad locations (`QHam.jbad`) of the set of the locations to which `Φ` is
attributed, a wait being attributed to the last location before it on its qubit. -/
noncomputable def jbadW (lv : JLevel A R) (τ : lv.B.L → ℕ) (Φ : Finset (lv.nextW τ).B.L) :
    Finset lv.B.L :=
  jbad lv (Φ.image (wattr lv.next.B.prog (lv.injTime τ)))

/-- **The bad locations of the circuit** for a set of faulty locations of the level `n`: the
reduction `QHam.jbadW`, iterated, and the attribution of the waits of the level `0`. -/
noncomputable def jbadToW (M : 𝓜) :
    (n : ℕ) → Finset (jlevelW M n).B.L → Finset (jlev0 M).B.L
  | 0, Φ => Φ.image (wattr (jlev0 M).B.prog (jtime0 M))
  | n + 1, Φ => jbadToW M n (jbadW (jlevelW M n) (jtimeW M n) Φ)

variable {E : Type*} [AddCommMonoid E]

/-- **The fault-path operators of the level `n`, grouped by their bad set in the circuit.** -/
noncomputable def jpushW (M : 𝓜) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (Ω : Finset (jlev0 M).B.L) : E :=
  ∑ Φ with jbadToW M n Φ = Ω, Wt Φ

/-- A sum over the fault paths of the level `n` whose bad set satisfies `P` is the sum of the
grouped operators over the sets satisfying `P`. -/
theorem SMagic.sum_jpushW (M : 𝓜) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (P : Finset (jlev0 M).B.L → Prop) [DecidablePred P] :
    ∑ Ω with P Ω, jpushW M n Wt Ω = ∑ Φ with P (jbadToW M n Φ), Wt Φ := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => P (jbadToW M n Φ))
    (t := univ.filter P) (g := jbadToW M n) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [jpushW, filter_filter]
  refine sum_congr (ext fun Φ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩

end Towers

/-- A sum over the fault paths of the level `n` whose bad set satisfies `P` is the sum of the
grouped operators over the sets satisfying `P`, for a register with one location per step. -/
theorem sum_jpushW {E : Type*} [AddCommMonoid E] (M : MagicIn A R) (n : ℕ)
    (Wt : Finset (jlevelW M n).B.L → E) (P : Finset (jlev0 M).B.L → Prop) [DecidablePred P] :
    ∑ Ω with P Ω, jpushW M n Wt Ω = ∑ Φ with P (jbadToW M n Φ), Wt Φ :=
  SMagic.sum_jpushW M n Wt P

/-- The number of locations attributed to one location of a level with its waits is at most
this. -/
def fillJ : ℕ := 3600

/-! ### The invariants of a filled level -/

section Fill

variable {lv : JLevel A R} {τ : lv.B.L → ℕ}

omit [Fintype R] [DecidableEq R] in
/-- The owner of a location of a level filled with waits is the owner of a location of the
latest step at or before its own that has a location. -/
theorem exists_own_fillW (x : (lv.fillW τ).B.L) :
    ∃ l, (lv.fillW τ).own x = lv.own l ∧ τ l ≤ wtime lv.B.prog τ x ∧
      ∀ l', τ l' ≤ wtime lv.B.prog τ x → τ l' ≤ τ l := by
  rcases x with l | c
  · exact ⟨l, rfl, le_rfl, fun _ h => h⟩
  · obtain ⟨-, -, -, -, hlt, -⟩ := isPrev_wattr lv.B.prog τ c
    exact ⟨_, rfl, lastLoc_spec _ ⟨_, hlt.le⟩⟩

omit [Fintype R] [DecidableEq R] in
/-- **The rank of the owner is monotone in the time step** in a level filled with waits, if it is
in the level. -/
theorem wtime_lt_of_rk_lt (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l')
    (x y : (lv.fillW τ).B.L) (h : A.rk ((lv.fillW τ).own x) < A.rk ((lv.fillW τ).own y)) :
    wtime lv.B.prog τ x < wtime lv.B.prog τ y := by
  obtain ⟨l, hl, hlx, hmx⟩ := exists_own_fillW x
  obtain ⟨l', hl', hly, -⟩ := exists_own_fillW y
  rw [hl, hl'] at h
  have h1 := hrk l l' h
  by_contra hle
  have := hmx l' (hly.trans (not_lt.mp hle))
  omega

omit [Fintype R] [DecidableEq R] in
/-- **A level filled with waits is good** if the level satisfies the order-free invariants,
along a schedule whose time steps are monotone in the rank of the owners. -/
theorem _root_.LateMagic.jgood_fillW (hg : LateMagic.JPre A lv) (hτ : IsSched lv.B.prog τ)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l') :
    LateMagic.JGood A (lv.fillW τ) where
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

end Fill

/-! ### The schedule of the next level -/

section Next

variable {lv : JLevel A R} {τ : lv.B.L → ℕ}

/-- The locations of the injection prefix: the locations of the encoder of a register qubit on
its block. -/
theorem mem_epre_prog {B : Type} {ι : R → B}
    {a : (R × Fin 18) × CSSTower.Op (B × Fin 7)} (ha : a ∈ (epre ι).prog) :
    ∃ r, ∃ x ∈ encProg, a = ((r, x.1), mapOp7 (ι r) x.2) := by
  obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp ha
  obtain ⟨x, hx, rfl⟩ := mem_eblock hr
  exact ⟨r, x, hx, rfl⟩

/-- The labels of the encoder are in program order. -/
theorem encProg_pairwise_lt : encProg.Pairwise fun x y => x.1 < y.1 := by decide

/-- **The step of an encoder location**: the step `k` of the window of the first location on its
register qubit. -/
theorem injTime_inl (r : R) (k : Fin 18) :
    lv.injTime τ (Sum.inl (r, k)) = 468 * τ (lv.wl r) + k.val := by
  change τ (lv.wl r) * 468 + k.val = _
  rw [Nat.mul_comm]

/-- **The step of a simulated location**: its step in the simulation, which lies in the steps
`450 j`, …, `450 j + 449` for the step `j` of its owner, shifted by `18` steps per window. -/
theorem injTime_inr (s : (sft (fixT lv.B lv.regT)).L) :
    lv.injTime τ (Sum.inr s) =
        sftTime (fixT lv.B lv.regT) τ s + 18 * τ (owner lv.fP s) + 18 ∧
      450 * τ (owner lv.fP s) ≤ sftTime (fixT lv.B lv.regT) τ s ∧
      sftTime (fixT lv.B lv.regT) τ s < 450 * τ (owner lv.fP s) + 450 := by
  have hw := sftTime_window_owner (fixT lv.B lv.regT) τ s
  rw [Nat.mul_comm] at hw
  exact ⟨rfl, hw⟩

/-- Two simulated locations are performed in the same order in the next level as in the
simulation. -/
theorem injTime_inr_lt_inr {s s' : (sft (fixT lv.B lv.regT)).L} :
    lv.injTime τ (Sum.inr s) < lv.injTime τ (Sum.inr s') ↔
      sftTime (fixT lv.B lv.regT) τ s < sftTime (fixT lv.B lv.regT) τ s' := by
  obtain ⟨e, h1, h2⟩ := injTime_inr (lv := lv) (τ := τ) s
  obtain ⟨e', h1', h2'⟩ := injTime_inr (lv := lv) (τ := τ) s'
  constructor <;> intro h <;> omega

/-- **The rank of the owner is monotone in the time step** in the next level, if it is in the
level. -/
theorem injTime_lt_of_rk_lt
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l')
    (x y : lv.next.B.L) (h : A.rk (lv.next.own x) < A.rk (lv.next.own y)) :
    lv.injTime τ x < lv.injTime τ y := by
  rcases x with ⟨r, k⟩ | s <;> rcases y with ⟨r', k'⟩ | s'
  · have h1 : τ (lv.wl r) < τ (lv.wl r') := hrk _ _ h
    rw [injTime_inl, injTime_inl]
    omega
  · have h1 : τ (lv.wl r) < τ (owner lv.fP s') := hrk _ _ h
    obtain ⟨e, h2, -⟩ := injTime_inr (lv := lv) (τ := τ) s'
    rw [injTime_inl, e]
    omega
  · have h1 : τ (owner lv.fP s) < τ (lv.wl r') := hrk _ _ h
    obtain ⟨e, -, h2⟩ := injTime_inr (lv := lv) (τ := τ) s
    rw [injTime_inl, e]
    omega
  · have h1 : τ (owner lv.fP s) < τ (owner lv.fP s') := hrk _ _ h
    obtain ⟨e, -, h2⟩ := injTime_inr (lv := lv) (τ := τ) s
    obtain ⟨e', h3, -⟩ := injTime_inr (lv := lv) (τ := τ) s'
    rw [e, e']
    omega

/-- **An encoder location precedes the simulation locations sharing a qubit with it**: the
simulation acts on a register block only from the window of the first location on its qubit,
after the encoders of that window. -/
theorem injTime_enc_lt (hg : LateMagic.JGood A lv) (hτ : IsSched lv.B.prog τ)
    {a : (R × Fin 18) × CSSTower.Op (sft (fixT lv.B lv.regT)).Q}
    (ha : a ∈ (injPre (fixT lv.B lv.regT) lv.ι).prog)
    {z : (sft (fixT lv.B lv.regT)).L × CSSTower.Op (sft (fixT lv.B lv.regT)).Q}
    (hz : z ∈ (sft (fixT lv.B lv.regT)).prog) {qb : (sft (fixT lv.B lv.regT)).Q}
    (hq : qb ∈ opSupp a.2) (hq' : qb ∈ opSupp z.2) :
    lv.injTime τ (Sum.inl a.1) < lv.injTime τ (Sum.inr z.1) := by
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
  obtain ⟨e, h1, h2⟩ := injTime_inr (lv := lv) (τ := τ) z.1
  have hk := x.1.isLt
  rw [injTime_inl, e]
  omega

/-- **The next level is scheduled** if the level is: an encoder location precedes, in its
window, the simulation of the first location on its register qubit. -/
theorem isSched_next (hg : LateMagic.JGood A lv) (hτ : IsSched lv.B.prog τ) :
    IsSched lv.next.B.prog (lv.injTime τ) := by
  have hS := isSched_sftTime (fixT lv.B lv.regT) τ (isSched_fixP lv.regT hτ)
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr ?_
    change ((Finset.univ : Finset R).toList.flatMap (eblock _)).Pairwise _
    refine List.pairwise_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · refine List.pairwise_map.mpr (List.pairwise_map.mpr
        (encProg_pairwise_lt.imp fun {x y} hxy _ => ?_))
      have : x.1.val < y.1.val := hxy
      change lv.injTime τ (Sum.inl (r, x.1)) < lv.injTime τ (Sum.inl (r, y.1))
      rw [injTime_inl, injTime_inl]
      omega
    · refine (Finset.nodup_toList _).imp fun {r r'} hne a ha b hb hd => ?_
      exfalso
      obtain ⟨qb, hq, hq'⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨x, -, rfl⟩ := mem_eblock ha
      obtain ⟨y, -, rfl⟩ := mem_eblock hb
      have h1 := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq)
      have h2 := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq')
      exact hne (hg.inj (Sum.inl_injective (h1.symm.trans h2)))
  · exact List.pairwise_map.mpr (hS.imp fun h hd => injTime_inr_lt_inr.mpr (h hd))
  · intro a ha b hb hd
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨qb, hq, hq'⟩ := Finset.not_disjoint_iff.mp hd
    exact injTime_enc_lt hg hτ ha' hb' hq hq'

/-- **No qubit of the next level waits long**: a qubit of a location of the next level that is
acted on later is acted on within `936` steps. -/
theorem exists_next_lt_injTime (hg : LateMagic.JGood A lv) (hτ : IsSched lv.B.prog τ)
    (hfull : IsFull lv.B.prog τ) :
    ∀ z ∈ lv.next.B.prog, ∀ y₁ ∈ lv.next.B.prog, ∀ qb ∈ opSupp z.2, qb ∈ opSupp y₁.2 →
      lv.injTime τ z.1 < lv.injTime τ y₁.1 → ∃ y ∈ lv.next.B.prog, qb ∈ opSupp y.2 ∧
        lv.injTime τ z.1 < lv.injTime τ y.1 ∧
          lv.injTime τ y.1 < lv.injTime τ z.1 + 936 := by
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
    obtain ⟨e, h1, h2⟩ := injTime_inr (lv := lv) (τ := τ) (gs lv.fP (lv.wl r) g)
    have hk := x.1.isLt
    refine ⟨(Sum.inr (gs lv.fP (lv.wl r) g), gadOp (lv.wl r) (CSSTower.Op.wait (lv.ι r)) g),
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨_, hy0, hw⟩, rfl⟩),
      ?_, ?_, ?_⟩
    · have he : qb = (Sum.inl (lv.ι r), qb.2) := Prod.ext hb rfl
      rw [he]
      exact hgq
    · change lv.injTime τ (Sum.inl (r, x.1)) < lv.injTime τ (Sum.inr (gs lv.fP (lv.wl r) g))
      rw [injTime_inl, e]
      omega
    · change lv.injTime τ (Sum.inr (gs lv.fP (lv.wl r) g)) <
        lv.injTime τ (Sum.inl (r, x.1)) + 936
      rw [injTime_inl, e]
      omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp hy₁ with hy₁ | hy₁
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy₁
      exact absurd hlt (not_lt.mpr (injTime_enc_lt hg hτ ha hb hq₁ hq).le)
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hy₁
      obtain ⟨y, hy, hqy, h1, h2⟩ := exists_next_lt (fixT lv.B lv.regT) τ
        (isSched_fixP lv.regT hτ) (isFull_fixP lv.regT hfull) hb hb' hq hq₁
        (injTime_inr_lt_inr.mp hlt)
      refine ⟨(Sum.inr y.1, y.2), List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), hqy,
        injTime_inr_lt_inr.mpr h1, ?_⟩
      obtain ⟨e, h3, h4⟩ := injTime_inr (lv := lv) (τ := τ) b.1
      obtain ⟨e', h5, h6⟩ := injTime_inr (lv := lv) (τ := τ) y.1
      change lv.injTime τ (Sum.inr y.1) < lv.injTime τ (Sum.inr b.1) + 936
      rw [e, e']
      omega

/-- **The size of the next level**: at most `468` locations per location of the level, the `18`
locations of the encoder of every register qubit and at most `450` of the simulation. -/
theorem card_next_le (hg : LateMagic.JGood A lv) :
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

section Towers

variable {𝓜 : Type} [SMagic 𝓜 A R]

/-- **The invariants of the level `n`**: it is good, scheduled, and the rank of the owner is
monotone in the time step. -/
theorem jlevelW_invariants (M : 𝓜) (n : ℕ) :
    LateMagic.JGood A (jlevelW M n) ∧ IsSched (jlevelW M n).B.prog (jtimeW M n) ∧
      ∀ l l', A.rk ((jlevelW M n).own l) < A.rk ((jlevelW M n).own l') →
        jtimeW M n l < jtimeW M n l' := by
  induction n with
  | zero =>
    have hτ := isSched_jtime0 M
    have hrk : ∀ l l', A.rk ((jlev0 M).own l) < A.rk ((jlev0 M).own l') →
      jtime0 M l < jtime0 M l' := (SMagic.reg M).rank
    exact ⟨LateMagic.jgood_fillW (jgood_lev0 M).toJPre hτ hrk, isSched_wprog hτ,
      wtime_lt_of_rk_lt hrk⟩
  | succ n ih =>
    obtain ⟨hg, hτ, hrk⟩ := ih
    have hτ' := isSched_next hg hτ
    have hrk' := injTime_lt_of_rk_lt hrk
    exact ⟨LateMagic.jgood_fillW hg.next_pre hτ' hrk', isSched_wprog hτ', wtime_lt_of_rk_lt hrk'⟩

/-- **The levels are good**: the invariants `LateMagic.JGood` hold at every level of the tower with
its waits. -/
theorem SMagic.jgood_levelW (M : 𝓜) (n : ℕ) : LateMagic.JGood A (jlevelW M n) :=
  (jlevelW_invariants M n).1

/-- **The levels are good for a magic register of minimal rank**: the invariants `MInj.JGood` hold
at every level of the tower with its waits. -/
theorem jgood_levelW (M : MagicIn A R) (n : ℕ) : JGood A (jlevelW M n) where
  toLate := SMagic.jgood_levelW M n
  minr := by
    have h : ∀ (lv : JLevel A R) (τ : lv.B.L → ℕ),
        (∀ r t, A.rk (lv.own (lv.wl r)) ≤ A.rk (lv.own t)) →
        ∀ r t, A.rk ((lv.fillW τ).own ((lv.fillW τ).wl r)) ≤ A.rk ((lv.fillW τ).own t) :=
      fun lv τ h r t => by rcases t with l | c <;> exact h r _
    induction n with
    | zero => exact h _ _ M.minr
    | succ n ih => exact h _ _ fun r t => by rcases t with x | s <;> exact ih _ _

/-- **The next level is scheduled before its waits are added**: two locations of the encoders
and the simulation of a level on a common qubit are performed at different steps, in the order
of the program. -/
theorem isSched_injTime (M : 𝓜) (n : ℕ) :
    IsSched (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) :=
  isSched_next (jlevelW_invariants M n).1 (jlevelW_invariants M n).2.1

/-- **The levels are scheduled**: two locations of a level on a common qubit are performed at
different steps, in the order of the program. -/
theorem isSched_jtimeW (M : 𝓜) (n : ℕ) :
    IsSched (jlevelW M n).B.prog (jtimeW M n) :=
  (jlevelW_invariants M n).2.1

/-- **Every waiting step is a location**: at every level a location acts on every alive qubit
at every step. -/
theorem isFull_jtimeW (M : 𝓜) (n : ℕ) : IsFull (jlevelW M n).B.prog (jtimeW M n) := by
  cases n
  · exact isFull_wprog _ _
  · exact isFull_wprog _ _

/-- **A location is scheduled after the locations of smaller rank**: the rank of the logical
location owning a location is a monotone function of its time step. -/
theorem rank_jtimeW (M : 𝓜) (n : ℕ) (l l' : (jlevelW M n).B.L)
    (h : A.rk ((jlevelW M n).own l) < A.rk ((jlevelW M n).own l')) :
    jtimeW M n l < jtimeW M n l' :=
  (jlevelW_invariants M n).2.2 l l' h

open scoped Classical in
/-- **No qubit waits long**: at most `QHam.fillJ` locations of the next level with its waits
are attributed to one location of the next level. -/
theorem card_fibre_nextW_le (M : 𝓜) (n : ℕ) (s : (jlevelW M n).next.B.L) :
    #{x : (jlevelW M (n + 1)).B.L |
      wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) x = s} ≤ fillJ := by
  obtain ⟨hg, hτ, -⟩ := jlevelW_invariants M n
  convert (card_wattr_fibre_le_of_gap (jlevelW M n).next.B.nodup (jlevelW M n).next.B.complete
    936 (exists_next_lt_injTime hg hτ (isFull_jtimeW M n)) s).trans
      (show 2 * 936 + 1 ≤ fillJ by norm_num [fillJ]) using 1
  exact card_bij (fun a _ => a) (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => h) fun b hb => ⟨b, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩

/-- **The size of the levels**: the level `n` has at most `(468 · fillJ) ^ n` locations per
location of the circuit with its waiting steps. -/
theorem card_jlevelW_le_level0 (M : 𝓜) (n : ℕ) : Fintype.card (jlevelW M n).B.L ≤
    (468 * fillJ) ^ n * Fintype.card (jlevelW M 0).B.L := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
  | succ n ih =>
    have h1 : Fintype.card (jlevelW M (n + 1)).B.L ≤
        fillJ * Fintype.card (jlevelW M n).next.B.L := by
      classical
      have h := card_eq_sum_card_fiberwise (s := (univ : Finset (jlevelW M (n + 1)).B.L))
        (t := univ) (f := fun x : (jlevelW M (n + 1)).B.L =>
          wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) x)
        fun _ _ => mem_univ _
      rw [card_univ] at h
      rw [h]
      calc _ ≤ ∑ _s : (jlevelW M n).next.B.L, fillJ :=
            sum_le_sum fun s _ => by convert card_fibre_nextW_le M n s
        _ = fillJ * Fintype.card (jlevelW M n).next.B.L := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    have h2 := card_next_le (SMagic.jgood_levelW M n)
    calc _ ≤ fillJ * (468 * ((468 * fillJ) ^ n * Fintype.card (jlevelW M 0).B.L)) :=
          h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ ih)))
      _ = (468 * fillJ) ^ (n + 1) * Fintype.card (jlevelW M 0).B.L := by ring

/-- The level `0` contains the locations of the circuit. -/
theorem card_le_card_jlevelW_zero (M : 𝓜) :
    Fintype.card A.C.L ≤ Fintype.card (jlevelW M 0).B.L :=
  Fintype.card_le_of_injective (Sum.inl : A.C.L → (wfill (jlev0 M).B (jtime0 M)).L)
    Sum.inl_injective

end Towers

/-- **The size of the levels** with one location per time step at the level `0`: the level `n`
has at most `(468 · fillJ) ^ n · 3 N²` locations, `N` the number of locations of the circuit. -/
theorem card_jlevelW_le (M : MagicIn A R) (n : ℕ) :
    Fintype.card (jlevelW M n).B.L ≤ (468 * fillJ) ^ n * (3 * Fintype.card A.C.L ^ 2) :=
  (card_jlevelW_le_level0 M n).trans (Nat.mul_le_mul_left _ (card_wfill_seqTime_le (jlev0 M).B))

end QHam
