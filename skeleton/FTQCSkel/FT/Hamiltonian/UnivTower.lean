/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicRates
import FTQCLean.FT.Hamiltonian.WaitTower
import FTQCLean.FT.Hamiltonian.WaitModel

/-!
# The tower with injected magic states, scheduled, with its waiting steps as locations

The tower `MInj.jlevel` injects a register of raw magic states at every level and has no
schedule: a qubit that waits is coupled to the bath only where the circuit has a wait location.
This file builds the same tower with a schedule constructed at every level and with a wait
location on every qubit at every step between its first and its last location, as
`QHam.towerW` does for Clifford circuits.

* The level `0` is the circuit with one location per time step, filled with waits.
* The next level of a scheduled level is the encoders of the register followed by the
  fault-tolerant simulation of the level; the simulation of the step `j` occupies the steps
  `450 (j + 1)`, …, `450 (j + 1) + 449`, and the encoder of a register qubit the last `18` steps
  of the window before that of its first location. It is then filled with waits.

A wait is owned by the logical location owning a location of the latest step at or before its
own that has a location, so that the rank of the owner is a monotone function of the time step,
as a Hamiltonian model with feed-forward (`QHam.FFHamModel`) requires.

## Main definitions

* `MInj.JLevel.fillW`, `MInj.JLevel.nextW`: a level filled with waits, the next level.
* `QHam.jlevelW M n`, `QHam.jtimeW M n`: the level `n` and its schedule.
* `QHam.jbadToW M n Φ`: the bad locations of the circuit for the faults `Φ` of the level `n`.
* `QHam.jpushW`: the fault-path operators of a level grouped by their bad set.

## Main statements

* `QHam.jgood_levelW`, `QHam.isSched_injTime`, `QHam.isSched_jtimeW`, `QHam.isFull_jtimeW`,
  `QHam.rank_jtimeW`: the invariants of the levels.
* `QHam.card_fibre_nextW_le`: at most `QHam.fillJ` locations are attributed to one location.
* `QHam.card_jlevelW_le`: the size of the level `n`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (magic-state injection), Section 14.3 (concatenation), Definition 15.2 (p. 308) and
Theorem 15.5 (p. 309): every qubit of the computer is in a location at every time step.
-/

open Matrix Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **A location of the latest step at or before `j` that has a location**, `d` if there is
none. -/
noncomputable def lastLoc {L : Type} (τ : L → ℕ) (j : ℕ) (d : L) : L :=
  open Classical in
  if h : ∃ l, τ l ≤ j ∧ ∀ l', τ l' ≤ j → τ l' ≤ τ l then h.choose else d

end QHam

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

/-- **The schedule of the next level**: the simulation of the step `j` in the window of the
steps `450 (j + 1)`, …, `450 (j + 1) + 449`; the `18` locations of the encoder of a register
qubit in the last `18` steps of the window before that of its first location. -/
def injTime (lv : JLevel A R) (τ : lv.B.L → ℕ) : lv.next.B.L → ℕ :=
  Sum.elim (fun x : R × Fin 18 => τ (lv.wl x.1) * 450 + 432 + x.2.val)
    fun s : (sft (fixT lv.B lv.regT)).L => sftTime (fixT lv.B lv.regT) τ s + 450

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
/-- A level with a time step for every location. -/
structure TLev where
  /-- The level. -/
  lv : JLevel A R
  /-- The time step of every location. -/
  time : lv.B.L → ℕ

/-- The tower with its schedules. -/
noncomputable def jtowerW (M : MagicIn A R) : ℕ → TLev A R
  | 0 => ⟨(jlevel0 M).fillW (seqTime (jlevel0 M).B),
      wtime (jlevel0 M).B.prog (seqTime (jlevel0 M).B)⟩
  | k + 1 => ⟨(jtowerW M k).lv.nextW (jtowerW M k).time,
      wtime (jtowerW M k).lv.next.B.prog ((jtowerW M k).lv.injTime (jtowerW M k).time)⟩

/-- **The tower with injected magic states, scheduled and filled with waits**: its level `n`. -/
noncomputable def jlevelW (M : MagicIn A R) (n : ℕ) : JLevel A R :=
  (jtowerW M n).lv

/-- The schedule of the level `n`. -/
noncomputable def jtimeW (M : MagicIn A R) (n : ℕ) : (jlevelW M n).B.L → ℕ :=
  (jtowerW M n).time

/-- The level `0` is the circuit with one location per time step, filled with waits. -/
theorem jlevelW_zero (M : MagicIn A R) :
    jlevelW M 0 = (jlevel0 M).fillW (seqTime (jlevel0 M).B) :=
  rfl

/-- A level is the next level of the level below, with its waits. -/
theorem jlevelW_succ (M : MagicIn A R) (n : ℕ) :
    jlevelW M (n + 1) = (jlevelW M n).nextW (jtimeW M n) :=
  rfl

/-- The schedule of a level is the schedule of the next level of the level below. -/
theorem jtimeW_succ (M : MagicIn A R) (n : ℕ) :
    jtimeW M (n + 1) = wtime (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) :=
  rfl

/-- **The bad locations of a level** for a set `Φ` of faulty locations of the next level with
its waits: the bad locations (`QHam.jbad`) of the set of the locations to which `Φ` is
attributed, a wait being attributed to the last location before it on its qubit. -/
noncomputable def jbadW (lv : JLevel A R) (τ : lv.B.L → ℕ) (Φ : Finset (lv.nextW τ).B.L) :
    Finset lv.B.L :=
  jbad lv (Φ.image (wattr lv.next.B.prog (lv.injTime τ)))

/-- **The bad locations of the circuit** for a set of faulty locations of the level `n`: the
reduction `QHam.jbadW`, iterated, and the attribution of the waits of the level `0`. -/
noncomputable def jbadToW (M : MagicIn A R) :
    (n : ℕ) → Finset (jlevelW M n).B.L → Finset (jlevel M 0).B.L
  | 0, Φ => Φ.image (wattr (jlevel0 M).B.prog (seqTime (jlevel0 M).B))
  | n + 1, Φ => jbadToW M n (jbadW (jlevelW M n) (jtimeW M n) Φ)

variable {E : Type*} [AddCommMonoid E]

/-- **The fault-path operators of the level `n`, grouped by their bad set in the circuit.** -/
noncomputable def jpushW (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (Ω : Finset (jlevel M 0).B.L) : E :=
  ∑ Φ with jbadToW M n Φ = Ω, Wt Φ

/-- A sum over the fault paths of the level `n` whose bad set satisfies `P` is the sum of the
grouped operators over the sets satisfying `P`. -/
theorem sum_jpushW (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (P : Finset (jlevel M 0).B.L → Prop) [DecidablePred P] :
    ∑ Ω with P Ω, jpushW M n Wt Ω = ∑ Φ with P (jbadToW M n Φ), Wt Φ := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => P (jbadToW M n Φ))
    (t := univ.filter P) (g := jbadToW M n) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [jpushW, filter_filter]
  refine sum_congr (ext fun Φ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩

/-- The number of locations attributed to one location of a level with its waits is at most
this. -/
def fillJ : ℕ := 3600

/-! ### Schedules of filled programs -/

section Generic

variable {L Q : Type} [DecidableEq Q]

/-- **The latest step with a location**: if a location is performed at the step `j` or before,
`lastLoc τ j d` is performed at the latest step at or before `j` that has a location. -/
theorem lastLoc_spec [Finite L] {τ : L → ℕ} {j : ℕ} (d : L) (h : ∃ l, τ l ≤ j) :
    τ (lastLoc τ j d) ≤ j ∧ ∀ l, τ l ≤ j → τ l ≤ τ (lastLoc τ j d) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have hex : ∃ l, τ l ≤ j ∧ ∀ l', τ l' ≤ j → τ l' ≤ τ l := by
    obtain ⟨l0, hl0⟩ := h
    obtain ⟨l, hl, hmax⟩ := (univ.filter fun l => τ l ≤ j).exists_max_image τ
      ⟨l0, by simpa using hl0⟩
    exact ⟨l, (mem_filter.mp hl).2, fun l' hl' => hmax l' (by simpa using hl')⟩
  simp only [lastLoc, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- In a scheduled program, a location acting on `q` is not performed before the first location
on `q`. -/
theorem le_of_firstOn {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) {q : Q}
    {s : L} (h : FirstOn q s P) {x : L × CSSTower.Op Q} (hx : x ∈ P) (hq : q ∈ opSupp x.2) :
    τ s ≤ τ x.1 := by
  obtain ⟨P1, P2, rfl, hP1⟩ := h
  rcases List.mem_append.mp hx with hx | hx
  · exact absurd ((mem_opSupp_iff_mem_supp _ _).mp hq) (hP1 x hx)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · have h2 := (List.pairwise_append.mp hτ).2.1
      rw [List.pairwise_cons] at h2
      exact (h2.1 x hx (Finset.not_disjoint_iff.mpr ⟨q, by simp [opSupp], hq⟩)).le

/-- Turning waits into preparations keeps a schedule. -/
theorem isSched_fixP {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (T : Finset Q)
    (h : IsSched P τ) : IsSched (fixP T P) τ := by
  rw [isSched_iff_map] at h ⊢
  rw [map_fixP_opSupp]
  exact h

/-- Turning waits into preparations keeps the property that no alive qubit waits. -/
theorem isFull_fixP {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (T : Finset Q)
    (h : IsFull P τ) : IsFull (fixP T P) τ := by
  intro j q ha
  have key : ∀ p : L × Finset Q → Prop,
      (∃ x ∈ fixP T P, p (x.1, opSupp x.2)) ↔ ∃ x ∈ P, p (x.1, opSupp x.2) := by
    intro p
    rw [exists_mem_iff_map, exists_mem_iff_map, map_fixP_opSupp]
  obtain ⟨⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩⟩ := ha
  obtain ⟨x', hx', h1', h2'⟩ := (key fun z => q ∈ z.2 ∧ τ z.1 ≤ j).mp ⟨x, hx, h1, h2⟩
  obtain ⟨y', hy', h3', h4'⟩ := (key fun z => q ∈ z.2 ∧ j ≤ τ z.1).mp ⟨y, hy, h3, h4⟩
  obtain ⟨z, hz, h5, h6⟩ := h j q ⟨⟨x', hx', h1', h2'⟩, ⟨y', hy', h3', h4'⟩⟩
  exact (key fun z => τ z.1 = j ∧ q ∈ z.2).mpr ⟨z, hz, h5, h6⟩

variable [Fintype L] [Fintype Q]

/-- **The filled program acts on prepared qubits**, the qubits of `S` being prepared initially,
if the program does and is scheduled. -/
theorem prepFirstH_wprog_of {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    {g : L → Bool} {S : Set Q} (hP : PrepFirstH g S P) :
    PrepFirstH (Sum.elim g fun _ => false) S (wprog P τ) := by
  rw [prepFirstH_iff] at hP ⊢
  intro A x B hW q hq
  have hx : x ∈ wprog P τ := hW ▸ List.mem_append_right _ List.mem_cons_self
  rcases mem_wprog.mp hx with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨A', B', hP'⟩ := List.append_of_mem hy
    have hq' : Needs g y q := hq
    rcases hP A' y B' hP' q hq' with h | ⟨z, hz, hzq⟩
    · exact Or.inl h
    · right
      have hzP : z ∈ P := hP' ▸ List.mem_append_left _ hz
      have hlt : τ z.1 < τ y.1 := by
        have h := (List.pairwise_append.mp (hP' ▸ hτ)).2.2 z hz y List.mem_cons_self
        refine h (Finset.not_disjoint_iff.mpr ⟨q, ?_, mem_opSupp_of_needs hq'⟩)
        rw [hzq]
        exact Finset.mem_singleton_self q
      refine ⟨(Sum.inl z.1, z.2), ?_, hzq⟩
      have hzW : (Sum.inl z.1, z.2) ∈ wprog P τ := mem_wprog.mpr (Or.inl ⟨z, hzP, rfl⟩)
      rw [hW] at hzW
      rcases List.mem_append.mp hzW with h | h
      · exact h
      · have hs := sorted_wprog P τ
        rw [hW] at hs
        have h2 := (List.pairwise_append.mp hs).2.1
        rw [List.pairwise_cons] at h2
        rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg (fun e => wtime P τ e.1) h) (by
            simp only [wtime, Sum.elim_inl]; omega)
        · have := h2.1 _ h
          simp only [wtime, Sum.elim_inl] at this
          omega
  · exact absurd hq.1 (by simp)

/-- **The first location on a qubit stays first** when the waits are added. -/
theorem firstOn_wprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) {q : Q}
    {s : L} (h : FirstOn q s P) : FirstOn q (Sum.inl s) (wprog P τ) := by
  have hmem : ((Sum.inl s : L ⊕ WCell P τ), CSSTower.Op.wait q) ∈ wprog P τ := by
    obtain ⟨P1, P2, he, -⟩ := h
    exact mem_wprog.mpr (Or.inl ⟨(s, .wait q), he ▸ List.mem_append_right _ List.mem_cons_self,
      rfl⟩)
  have hle : ∀ e ∈ wprog P τ, q ∈ opSupp e.2 → τ s ≤ wtime P τ e.1 := by
    intro e he hq
    rcases mem_wprog.mp he with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
    · exact le_of_firstOn hτ h hy hq
    · obtain ⟨⟨x, hx, hqx, hxc⟩, -⟩ := c.property.1
      simp only [opSupp, Finset.mem_singleton] at hq
      subst hq
      exact (le_of_firstOn hτ h hx hqx).trans hxc
  obtain ⟨W1, W2, hW⟩ := List.append_of_mem hmem
  refine ⟨W1, W2, hW, fun e he hq => ?_⟩
  have hs : IsSched (wprog P τ) (wtime P τ) := isSched_wprog hτ
  rw [IsSched, hW] at hs
  have h1 : wtime P τ e.1 < wtime P τ (Sum.inl s) := (List.pairwise_append.mp hs).2.2 e he _
    List.mem_cons_self
    (Finset.not_disjoint_iff.mpr ⟨q, (mem_opSupp_iff_mem_supp _ _).mpr hq, by simp [opSupp]⟩)
  exact absurd h1 (not_lt.mpr
    (hle e (hW ▸ List.mem_append_left _ he) ((mem_opSupp_iff_mem_supp _ _).mpr hq)))

end Generic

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
/-- **The invariants pass to a level filled with waits** along a schedule whose time steps are
monotone in the rank of the owners. -/
theorem jgood_fillW (hg : JGood A lv) (hτ : IsSched lv.B.prog τ)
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
  minr r t := by
    rcases t with l | c
    · exact hg.minr r l
    · exact hg.minr r _

end Fill

/-! ### The schedule of the next level -/

section Next

variable {lv : JLevel A R} {τ : lv.B.L → ℕ}

omit [Fintype R] [DecidableEq R] in
/-- The locations of `FT(E)` replacing a location are performed in the window of its step. -/
theorem sftTime_window_owner {Out' : Type} (E : STower.Circuit Out') (τ : E.L → ℕ)
    (s : (sft E).L) :
    τ (owner E.prog s) * 450 ≤ sftTime E τ s ∧
      sftTime E τ s < τ (owner E.prog s) * 450 + 450 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((sft E).complete s)
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  rw [owner_of_mem_block (List.mem_map_of_mem (f := Prod.fst) hzx)]
  exact sftTime_window E τ hx hzx

/-- **The rank of the owner is monotone in the time step** in the next level, if it is in the
level. -/
theorem injTime_lt_of_rk_lt (hg : JGood A lv)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l')
    (x y : lv.next.B.L) (h : A.rk (lv.next.own x) < A.rk (lv.next.own y)) :
    lv.injTime τ x < lv.injTime τ y := by
  have hw : ∀ s, τ (owner lv.fP s) * 450 ≤ sftTime (fixT lv.B lv.regT) τ s ∧
      sftTime (fixT lv.B lv.regT) τ s < τ (owner lv.fP s) * 450 + 450 :=
    sftTime_window_owner (fixT lv.B lv.regT) τ
  rcases x with ⟨r, k⟩ | s <;> rcases y with ⟨r', k'⟩ | s'
  · exact absurd h (not_lt.mpr (hg.minr r' (lv.wl r)))
  · have h1 : τ (lv.wl r) < τ (owner lv.fP s') := hrk _ _ h
    have h2 := hw s'
    have h3 := k.isLt
    change τ (lv.wl r) * 450 + 432 + k.val < sftTime (fixT lv.B lv.regT) τ s' + 450
    omega
  · exact absurd h (not_lt.mpr (hg.minr r' _))
  · have h1 : τ (owner lv.fP s) < τ (owner lv.fP s') := hrk _ _ h
    have h2 := hw s
    have h3 := hw s'
    change sftTime (fixT lv.B lv.regT) τ s + 450 < sftTime (fixT lv.B lv.regT) τ s' + 450
    omega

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

/-- **An encoder location precedes the simulation locations sharing a qubit with it**: the
simulation acts on a register block only from the window of the first location on its qubit. -/
theorem injTime_enc_lt (hg : JGood A lv) (hτ : IsSched lv.B.prog τ)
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
  have hk := x.1.isLt
  change τ (lv.wl r) * 450 + 432 + x.1.val < sftTime (fixT lv.B lv.regT) τ z.1 + 450
  omega

/-- **The next level is scheduled** if the level is. -/
theorem isSched_next (hg : JGood A lv) (hτ : IsSched lv.B.prog τ) :
    IsSched lv.next.B.prog (lv.injTime τ) := by
  have hS := isSched_sftTime (fixT lv.B lv.regT) τ (isSched_fixP lv.regT hτ)
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr ?_
    change ((Finset.univ : Finset R).toList.flatMap (eblock _)).Pairwise _
    refine List.pairwise_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · refine List.pairwise_map.mpr (List.pairwise_map.mpr
        (encProg_pairwise_lt.imp fun {x y} hxy _ => ?_))
      have : x.1.val < y.1.val := hxy
      change τ (lv.wl r) * 450 + 432 + x.1.val < τ (lv.wl r) * 450 + 432 + y.1.val
      omega
    · refine (Finset.nodup_toList _).imp fun {r r'} hne a ha b hb hd => ?_
      exfalso
      obtain ⟨qb, hq, hq'⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨x, -, rfl⟩ := mem_eblock ha
      obtain ⟨y, -, rfl⟩ := mem_eblock hb
      have h1 := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq)
      have h2 := supp_mapOp7 _ _ ((mem_opSupp_iff_mem_supp _ _).mp hq')
      exact hne (hg.inj (Sum.inl_injective (h1.symm.trans h2)))
  · refine List.pairwise_map.mpr (hS.imp fun {x y} h hd => ?_)
    have := h hd
    change sftTime (fixT lv.B lv.regT) τ x.1 + 450 < sftTime (fixT lv.B lv.regT) τ y.1 + 450
    omega
  · intro a ha b hb hd
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨qb, hq, hq'⟩ := Finset.not_disjoint_iff.mp hd
    exact injTime_enc_lt hg hτ ha' hb' hq hq'

end Next

omit [Fintype R] [DecidableEq R] in
/-- At the level `0`, one location per time step, the rank of the owner is monotone in the time
step. -/
theorem rank_seqTime (M : MagicIn A R) (l l' : (jlevel0 M).B.L)
    (h : A.rk ((jlevel0 M).own l) < A.rk ((jlevel0 M).own l')) :
    seqTime (jlevel0 M).B l < seqTime (jlevel0 M).B l' := by
  have hs := (jgood_level0 M).sorted
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with hlt | he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((jlevel0 M).B.complete l)
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp ((jlevel0 M).B.complete l')
    have h2 := List.pairwise_iff_getElem.mp hs _ _ (seqTime_lt _ x'.1) (seqTime_lt _ x.1) hlt
    rw [getElem_seqTime _ hx', getElem_seqTime _ hx] at h2
    exact absurd h (not_lt.mpr h2)
  · have he' : l' = l := (List.idxOf_inj ((jlevel0 M).B.complete l')).mp he
    rw [he'] at h
    exact lt_irrefl _ h

/-- **The invariants of the level `n`**: it is good, scheduled, and the rank of the owner is
monotone in the time step. -/
theorem jlevelW_invariants (M : MagicIn A R) (n : ℕ) :
    JGood A (jlevelW M n) ∧ IsSched (jlevelW M n).B.prog (jtimeW M n) ∧
      ∀ l l', A.rk ((jlevelW M n).own l) < A.rk ((jlevelW M n).own l') →
        jtimeW M n l < jtimeW M n l' := by
  induction n with
  | zero =>
    have hτ := isSched_seqTime (jlevel0 M).B
    have hrk := rank_seqTime M
    exact ⟨jgood_fillW (jgood_level0 M) hτ hrk, isSched_wprog hτ, wtime_lt_of_rk_lt hrk⟩
  | succ n ih =>
    obtain ⟨hg, hτ, hrk⟩ := ih
    have hτ' := isSched_next hg hτ
    have hrk' := injTime_lt_of_rk_lt hg hrk
    exact ⟨jgood_fillW hg.next hτ' hrk', isSched_wprog hτ', wtime_lt_of_rk_lt hrk'⟩

/-- **The levels are good**: the invariants `MInj.JGood` hold at every level of the tower with
its waits. -/
theorem jgood_levelW (M : MagicIn A R) (n : ℕ) : JGood A (jlevelW M n) :=
  (jlevelW_invariants M n).1

/-- **The next level is scheduled before its waits are added**: two locations of the encoders
and the simulation of a level on a common qubit are performed at different steps, in the order
of the program. -/
theorem isSched_injTime (M : MagicIn A R) (n : ℕ) :
    IsSched (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) :=
  isSched_next (jlevelW_invariants M n).1 (jlevelW_invariants M n).2.1

/-- **The levels are scheduled**: two locations of a level on a common qubit are performed at
different steps, in the order of the program. -/
theorem isSched_jtimeW (M : MagicIn A R) (n : ℕ) :
    IsSched (jlevelW M n).B.prog (jtimeW M n) := by
  cases n
  · exact isSched_wprog (isSched_seqTime _)
  · exact isSched_wprog (isSched_injTime M _)

/-- **Every waiting step is a location**: at every level a location acts on every alive qubit
at every step. -/
theorem isFull_jtimeW (M : MagicIn A R) (n : ℕ) : IsFull (jlevelW M n).B.prog (jtimeW M n) := by
  cases n
  · exact isFull_wprog _ _
  · exact isFull_wprog _ _

/-- **A location is scheduled after the locations of smaller rank**: the rank of the logical
location owning a location is a monotone function of its time step. -/
theorem rank_jtimeW (M : MagicIn A R) (n : ℕ) (l l' : (jlevelW M n).B.L)
    (h : A.rk ((jlevelW M n).own l) < A.rk ((jlevelW M n).own l')) :
    jtimeW M n l < jtimeW M n l' :=
  (jlevelW_invariants M n).2.2 l l' h

-- SKEL unit=g15.univ_tower size=L route=card_wattr_fibre_le; encoder gaps below 468 steps
open scoped Classical in
/-- **No qubit waits long**: at most `QHam.fillJ` locations of the next level with its waits
are attributed to one location of the next level. -/
theorem card_fibre_nextW_le (M : MagicIn A R) (n : ℕ) (s : (jlevelW M n).next.B.L) :
    #{x : (jlevelW M (n + 1)).B.L |
      wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) x = s} ≤ fillJ := by
  sorry

-- SKEL unit=g15.univ_tower size=L route=two qubits per location at level 0; 468 fillJ a level
/-- **The size of the levels**: the level `n` has at most `(468 · fillJ) ^ n · 3 N²` locations,
`N` the number of locations of the circuit. -/
theorem card_jlevelW_le (M : MagicIn A R) (n : ℕ) :
    Fintype.card (jlevelW M n).B.L ≤ (468 * fillJ) ^ n * (3 * Fintype.card A.C.L ^ 2) := by
  sorry

end QHam
