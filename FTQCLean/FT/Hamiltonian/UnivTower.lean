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

/-- **No location has many waits attributed to it** if no qubit waits long: if a qubit of a
location acted on later is acted on within `G` steps, at most `2 G + 1` locations of the filled
program are attributed to one location. -/
theorem card_wattr_fibre_le_of_gap {P : List (L × CSSTower.Op Q)} {τ : L → ℕ}
    (hP : (P.map Prod.fst).Nodup) (hc : ∀ l, l ∈ P.map Prod.fst) (G : ℕ)
    (hgap : ∀ z ∈ P, ∀ y₁ ∈ P, ∀ qb ∈ opSupp z.2, qb ∈ opSupp y₁.2 → τ z.1 < τ y₁.1 →
      ∃ y ∈ P, qb ∈ opSupp y.2 ∧ τ z.1 < τ y.1 ∧ τ y.1 < τ z.1 + G)
    (s : L) [DecidablePred fun x : L ⊕ WCell P τ => wattr P τ x = s] :
    #{x : L ⊕ WCell P τ | wattr P τ x = s} ≤ 2 * G + 1 := by
  obtain ⟨z, hz, hzs⟩ := List.mem_map.mp (hc s)
  have hB : ∀ c : WCell P τ, wattr P τ (Sum.inr c) = s →
      ((c.val.1 : ℕ), c.val.2) ∈ Ioo (τ s) (τ s + G) ×ˢ opSupp z.2 := by
    intro c hcs
    obtain ⟨x, hx, hx1, hq, hlt, hmax⟩ := isPrev_wattr P τ c
    rw [hcs] at hx1 hlt hmax
    have hxz : x = z := List.inj_on_of_nodup_map hP hx hz (hx1.trans hzs.symm)
    rw [hxz] at hq
    obtain ⟨y, hy, hqy, hjy⟩ := c.property.1.2
    have hzy : τ z.1 < τ y.1 := by
      rw [hzs]
      exact lt_of_lt_of_le hlt hjy
    obtain ⟨y', hy', hqy', h1, h2⟩ := hgap z hz y hy _ hq hqy hzy
    rw [hzs] at h1 h2
    have h3 : (c.val.1 : ℕ) < τ y'.1 := by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.mp h) with h | h
      · have := hmax y' hy' hqy' h
        omega
      · exact c.property.2 ⟨y', hy', h, hqy'⟩
    simp only [mem_product, mem_Ioo]
    exact ⟨⟨hlt, by omega⟩, hq⟩
  let g : L ⊕ WCell P τ → Option (ℕ × Q) :=
    Sum.elim (fun _ => none) fun c => some ((c.val.1 : ℕ), c.val.2)
  have hcard := card_le_card_of_injOn g
    (s := univ.filter fun x => wattr P τ x = s)
    (t := insert none ((Ioo (τ s) (τ s + G) ×ˢ opSupp z.2).map Function.Embedding.some))
    (fun x hx => by
      rcases x with l | c
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_map_of_mem _ (hB c (mem_filter.mp hx).2)))
    (fun x hx x' hx' he => by
      have hx := (mem_filter.mp hx).2
      have hx' := (mem_filter.mp hx').2
      rcases x with l | c <;> rcases x' with l' | c'
      · simp only [wattr_inl] at hx hx'
        rw [hx, hx']
      · simp [g] at he
      · simp [g] at he
      · simp only [g, Sum.elim_inr, Option.some.injEq, Prod.mk.injEq] at he
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext he.1) he.2)))
  refine hcard.trans ((card_insert_le _ _).trans ?_)
  rw [card_map, card_product, Nat.card_Ioo, Nat.add_sub_cancel_left]
  have h2 : #(opSupp z.2) ≤ 2 := by
    rcases z with ⟨l, op⟩
    cases op with
    | cnot a b h => exact card_le_two
    | _ => simp [opSupp]
  have := Nat.mul_le_mul (Nat.sub_le G 1) h2
  omega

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

omit [Fintype R] [DecidableEq R] in
/-- **The invariants pass to a level filled with waits** along a schedule whose time steps are
monotone in the rank of the owners. -/
theorem jgood_fillW (hg : JGood A lv) (hτ : IsSched lv.B.prog τ)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l') :
    JGood A (lv.fillW τ) :=
  have h := LateMagic.jgood_fillW hg.toLate.toJPre hτ hrk
  { h with
    minr := fun r t => by
      rcases t with l | c
      · exact hg.minr r l
      · exact hg.minr r _ }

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

/-- **No qubit of the next level waits long**: a qubit of a location of the next level that is
acted on later is acted on within `900` steps; an encoder qubit within `468` steps, by the
simulation of the first location on its register qubit. -/
theorem exists_next_lt_injTime (hg : JGood A lv) (hτ : IsSched lv.B.prog τ)
    (hfull : IsFull lv.B.prog τ) :
    ∀ z ∈ lv.next.B.prog, ∀ y₁ ∈ lv.next.B.prog, ∀ qb ∈ opSupp z.2, qb ∈ opSupp y₁.2 →
      lv.injTime τ z.1 < lv.injTime τ y₁.1 → ∃ y ∈ lv.next.B.prog, qb ∈ opSupp y.2 ∧
        lv.injTime τ z.1 < lv.injTime τ y.1 ∧ lv.injTime τ y.1 < lv.injTime τ z.1 + 900 := by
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
    have hk := x.1.isLt
    refine ⟨(Sum.inr (gs lv.fP (lv.wl r) g), gadOp (lv.wl r) (CSSTower.Op.wait (lv.ι r)) g),
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨_, hy0, hw⟩, rfl⟩),
      ?_, ?_, ?_⟩
    · have he : qb = (Sum.inl (lv.ι r), qb.2) := Prod.ext hb rfl
      rw [he]
      exact hgq
    · change τ (lv.wl r) * 450 + 432 + x.1.val <
        sftTime (fixT lv.B lv.regT) τ (gs lv.fP (lv.wl r) g) + 450
      omega
    · change sftTime (fixT lv.B lv.regT) τ (gs lv.fP (lv.wl r) g) + 450 <
        τ (lv.wl r) * 450 + 432 + x.1.val + 900
      omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp hy₁ with hy₁ | hy₁
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy₁
      exact absurd hlt (not_lt.mpr (injTime_enc_lt hg hτ ha hb hq₁ hq).le)
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hy₁
      have hlt' : sftTime (fixT lv.B lv.regT) τ b.1 < sftTime (fixT lv.B lv.regT) τ b'.1 := by
        have : sftTime (fixT lv.B lv.regT) τ b.1 + 450 <
            sftTime (fixT lv.B lv.regT) τ b'.1 + 450 := hlt
        omega
      obtain ⟨y, hy, hqy, h1, h2⟩ := exists_next_lt (fixT lv.B lv.regT) τ
        (isSched_fixP lv.regT hτ) (isFull_fixP lv.regT hfull) hb hb' hq hq₁ hlt'
      refine ⟨(Sum.inr y.1, y.2), List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), hqy,
        ?_, ?_⟩
      · change sftTime (fixT lv.B lv.regT) τ b.1 + 450 < sftTime (fixT lv.B lv.regT) τ y.1 + 450
        omega
      · change sftTime (fixT lv.B lv.regT) τ y.1 + 450 <
          sftTime (fixT lv.B lv.regT) τ b.1 + 450 + 900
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

/-- **The size of the level `0`**: the circuit with one location per step, filled with waits, has
at most `3 N²` locations, `N` the number of locations of the circuit. -/
theorem card_wfill_seqTime_le {Out' : Type} (D : STower.Circuit Out') :
    Fintype.card (D.L ⊕ WCell D.prog (seqTime D)) ≤ 3 * Fintype.card D.L ^ 2 := by
  have hlen : D.prog.length = Fintype.card D.L := by
    have h1 := List.toFinset_card_of_nodup D.nodup
    rw [List.length_map] at h1
    rw [← h1, eq_univ_of_forall fun l => List.mem_toFinset.mpr (D.complete l), card_univ]
  set N := Fintype.card D.L
  set S : Finset D.Q := (D.prog.flatMap fun x => x.2.supp).toFinset
  have hS : #S ≤ 2 * N := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_flatMap, ← hlen]
    have := List.sum_le_length_nsmul (D.prog.map fun x => x.2.supp.length) 2 (by
      intro k hk
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hk
      cases x.2 <;> simp [Op.supp])
    simpa [mul_comm] using this
  have hW : Fintype.card (WCell D.prog (seqTime D)) ≤ wsteps (seqTime D) * #S := by
    rw [← card_range (wsteps (seqTime D)), ← card_product, ← card_univ]
    refine card_le_card_of_injOn (fun c => ((c.val.1 : ℕ), c.val.2)) (fun c _ => ?_)
      (fun c _ c' _ h => ?_)
    · obtain ⟨⟨x, hx, hq, -⟩, -⟩ := c.property.1
      exact mem_product.mpr ⟨mem_range.mpr c.val.1.isLt, List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨x, hx, (mem_opSupp_iff_mem_supp _ _).mp hq⟩)⟩
    · simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Fin.ext h.1) h.2)
  rw [Fintype.card_sum]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0] at hS ⊢
    have : #S = 0 := by omega
    rw [this, mul_zero] at hW
    omega
  · have hws : wsteps (seqTime D) ≤ N := by
      have : univ.sup (seqTime D) ≤ N - 1 := Finset.sup_le fun l _ => by
        have := seqTime_lt D l
        omega
      unfold wsteps
      omega
    have := Nat.mul_le_mul hws hS
    nlinarith

open scoped Classical in
/-- **No qubit waits long**: at most `QHam.fillJ` locations of the next level with its waits
are attributed to one location of the next level. -/
theorem card_fibre_nextW_le (M : MagicIn A R) (n : ℕ) (s : (jlevelW M n).next.B.L) :
    #{x : (jlevelW M (n + 1)).B.L |
      wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) x = s} ≤ fillJ := by
  obtain ⟨hg, hτ, -⟩ := jlevelW_invariants M n
  convert (card_wattr_fibre_le_of_gap (jlevelW M n).next.B.nodup (jlevelW M n).next.B.complete
    900 (exists_next_lt_injTime hg hτ (isFull_jtimeW M n)) s).trans
      (show 2 * 900 + 1 ≤ fillJ by norm_num [fillJ]) using 1
  exact card_bij (fun a _ => a) (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => h) fun b hb => ⟨b, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩

/-- **The size of the levels**: the level `n` has at most `(468 · fillJ) ^ n · 3 N²` locations,
`N` the number of locations of the circuit. -/
theorem card_jlevelW_le (M : MagicIn A R) (n : ℕ) :
    Fintype.card (jlevelW M n).B.L ≤ (468 * fillJ) ^ n * (3 * Fintype.card A.C.L ^ 2) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact card_wfill_seqTime_le (jlevel0 M).B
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
    have h2 := card_next_le (jgood_levelW M n).toLate
    calc _ ≤ fillJ * (468 * ((468 * fillJ) ^ n * (3 * Fintype.card A.C.L ^ 2))) :=
          h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ ih)))
      _ = (468 * fillJ) ^ (n + 1) * (3 * Fintype.card A.C.L ^ 2) := by ring

end QHam
