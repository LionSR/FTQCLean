/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WaitTower
import FTQCLean.FT.Hamiltonian.WaitModel
import FTQCLean.FT.Tower.MagicInject

/-!
# Schedules of programs filled with waits

A program with a schedule is filled with a wait location on every qubit at every step between
its first and its last location (`QHam.wprog`). This file collects what the levels of a tower
with injected magic states use about schedules of such programs.

## Main definitions

* `QHam.lastLoc`: a location of the latest step at or before a given one that has a location.

## Main statements

* `QHam.prepFirstH_wprog_of`, `QHam.firstOn_wprog`: a filled program acts on prepared qubits, and
  the first location on a qubit stays first.
* `QHam.isSched_fixP`, `QHam.isFull_fixP`: turning waits into preparations keeps schedules.
* `QHam.card_wattr_fibre_le_of_gap`: few waits are attributed to one location if no qubit waits
  long.
* `QHam.sftTime_window_owner`: the window of steps of the simulation of a location.
* `QHam.card_wfill_seqTime_le`: the size of a circuit with one location per step and its waits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308) and Theorem 15.5 (p. 309): every qubit of the computer is in a location
at every time step.
-/

open Matrix Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

section Generic

variable {L Q : Type} [DecidableEq Q]

/-- **A location of the latest step at or before `j` that has a location**, `d` if there is
none. -/
noncomputable def lastLoc {L : Type} (τ : L → ℕ) (j : ℕ) (d : L) : L :=
  open Classical in
  if h : ∃ l, τ l ≤ j ∧ ∀ l', τ l' ≤ j → τ l' ≤ τ l then h.choose else d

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

/-- The locations of `FT(E)` replacing a location are performed in the window of its step. -/
theorem sftTime_window_owner {Out' : Type} (E : STower.Circuit Out') (τ : E.L → ℕ)
    (s : (sft E).L) :
    τ (owner E.prog s) * 450 ≤ sftTime E τ s ∧
      sftTime E τ s < τ (owner E.prog s) * 450 + 450 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((sft E).complete s)
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  rw [owner_of_mem_block (List.mem_map_of_mem (f := Prod.fst) hzx)]
  exact sftTime_window E τ hx hzx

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

end QHam
