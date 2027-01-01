/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Instrument
import FTQCLean.FT.Threshold.AGP.Grid.UnivNoisy

/-!
# Universal computation on the grid as noisy circuits in time steps

Every level of the simulations of the circuits of `H`, `S`, `T`, `CNOT`, intermediate measurements
and feed-forward (`AGP.Grid.univFamily`) and of the circuits of instruments (`AGP.Grid.instrF`) is a
noisy circuit over the gate alphabet `Kit.magicAlphabet` on the square grid in time steps, or on two
of its rows. Its magic states are prepared where they arrive, and its measurement bases are chosen
on outcomes of earlier time steps. In the routed circuit an operation ends at least one time step
before the next one starts (`AGP.Grid.timed_route`), so a basis depends only on outcomes that are at
least two time steps older, as `AGP.Grid.gl_onGridInTime` needs.

## Main definitions

* `AGP.Grid.Timed`: a list of entries in the order of their times.
* `AGP.Grid.slotM`, `AGP.Grid.roundsM`: the magic states of a circuit with slots.

## Main statements

* `AGP.Grid.time_sorted_routeC`, `AGP.Grid.routeB_time`: the times of the routed circuit.
* `AGP.Grid.roundsN_onGridInTime`, `AGP.Grid.roundsN_onLines`: **the levels of the simulation of a
  circuit with magic slots are noisy circuits on the square grid, or on two rows, in time steps.**
* `AGP.Grid.univFamily_onGridInTime`, `AGP.Grid.univFamily_onLines`,
  `AGP.Grid.instrF_onGridInTime`, `AGP.Grid.instrF_onLines`: **the same for the family of the
  adaptive circuits and for circuits of instruments.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1, 14.10, Sections 12.3 and 15.2.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost Fault qrec)
open HilbertStrip HilbertMB HilbertMB.Kit
open BS5Fac (roundsU FCirc)

/-! ### The times of the routed circuit -/

section Times

variable {Q L : Type}

/-- **A list of entries in the order of their times**, from the time `a` to the time `b`, in which
the operations of the program act before the time `c`. -/
def Timed (a b c : ℕ) (E : List (REnt Q L)) : Prop :=
  E.Pairwise (fun x y => x.1.2.1 ≤ y.1.2.1) ∧
    ∀ x ∈ E, a ≤ x.1.2.1 ∧ x.1.2.1 < b ∧ (x.2.2.1 ≠ none → x.1.2.1 < c)

theorem Timed.append {a b b' c : ℕ} {E E' : List (REnt Q L)} (h : Timed a b c E)
    (h' : Timed b b' c E') (hab : a ≤ b) (hbb : b ≤ b') : Timed a b' c (E ++ E') := by
  refine ⟨List.pairwise_append.mpr ⟨h.1, h'.1, fun x hx y hy =>
    ((h.2 x hx).2.1.trans_le (h'.2 y hy).1).le⟩, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨h1, h2, h3⟩ := h.2 x hx
    exact ⟨h1, h2.trans_le hbb, h3⟩
  · obtain ⟨h1, h2, h3⟩ := h'.2 x hx
    exact ⟨hab.trans h1, h2, h3⟩

theorem timed_slice {t c : ℕ} {E : List (REnt Q L)} (h : ∀ x ∈ E, x.1.2.1 = t)
    (hc : ∀ x ∈ E, x.2.2.1 ≠ none → t < c) : Timed t (t + 1) c E :=
  ⟨List.pairwise_of_forall_mem_list fun x hx y hy => ((h x hx).trans (h y hy).symm).le,
    fun x hx => by
      rw [h x hx]
      exact ⟨le_rfl, Nat.lt_succ_self t, hc x hx⟩⟩

theorem timed_restR (k : ℕ) (e : Q → ℕ) (t c : ℕ) (R : List Q) :
    Timed t (t + 1) c (restR k e t R : List (REnt Q L)) := by
  refine timed_slice (fun x hx => ?_) fun x hx h => absurd ?_ h <;>
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    rfl

theorem timed_cons {k : ℕ} {e : Q → ℕ} {t c : ℕ} {R : List Q} {x : REnt Q L} (h : x.1.2.1 = t)
    (hc : x.2.2.1 ≠ none → t < c) : Timed t (t + 1) c (x :: restR k e t R) := by
  refine timed_slice (fun y hy => ?_) fun y hy => ?_ <;>
    rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    rfl
  · exact hc
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    exact fun h => absurd rfl h

variable {e : Q → ℕ} {U : List Q}

theorem timed_idle (k c : ℕ) (B : Q → Bool) : ∀ n t : ℕ,
    Timed t (t + n) c (idle k e U B t n : List (REnt Q L))
  | 0, _ => ⟨List.Pairwise.nil, by simp [idle]⟩
  | n + 1, t => by
    have h := (timed_restR (L := L) k e t c (U.filter B)).append (timed_idle k c B n (t + 1))
      (Nat.le_succ t) (Nat.le_add_right _ _)
    rwa [show t + 1 + n = t + (n + 1) by ring] at h

theorem timed_trip (k c : ℕ) (B : Q → Bool) (a : Q) : ∀ (ds : List (Option (Fin 4))) (t : ℕ)
    (p : ℤ × ℤ), Timed t (t + ds.length) c (trip k e U B a t p ds : List (REnt Q L))
  | [], _, _ => ⟨List.Pairwise.nil, by simp [trip]⟩
  | d :: ds, t, p => by
    have h := (timed_cons (L := L) (k := k) (e := e) (c := c) (R := U.filter B)
      (x := ((d, t, p), .wait a, none, k)) rfl fun h => absurd rfl h).append
        (timed_trip k c B a ds (t + 1) (p + unit d)) (Nat.le_succ t) (Nat.le_add_right _ _)
    rwa [show t + 1 + ds.length = t + (d :: ds).length by simp; ring] at h

variable [DecidableEq Q] {τ : ℕ}

/-- **The times of one operation**: its entries take `τ` time steps, and the operation itself is not
in the last one. -/
theorem timed_rblk (hτ : ∀ a c, 2 * gap e a c + 3 ≤ τ) (k T : ℕ) (A : Q → Bool) (l : L)
    (op : CSSTower.Op Q) : Timed T (T + τ) (T + τ - 1) (rblk e U τ k T A l op) := by
  have key : ∀ q : Q, Timed T (T + τ) (T + τ - 1) (one e U τ k T A l op q) := fun q => by
    have h1 := hτ q q
    have h := (timed_cons (L := L) (k := k) (e := e) (c := T + τ - 1) (R := U.filter (off A q))
      (x := ((none, T, home e q), op, some l, k)) rfl
        fun _ => show T < T + τ - 1 by omega).append
        (timed_idle (e := e) (U := U) k _ (regAfter A op) (τ - 1) (T + 1)) (Nat.le_succ T)
          (Nat.le_add_right _ _)
    rwa [show T + 1 + (τ - 1) = T + τ by omega] at h
  cases op with
  | prep q | meas q | wait q => exact key q
  | cnot a c hac =>
    have h1 := hτ a c
    have h2 := timed_trip (L := L) (e := e) (U := U) k (T + τ - 1) (off A a) a (goPath e a c) T
      (home e a)
    have h3 := timed_trip (L := L) (e := e) (U := U) k (T + τ - 1) (off A a) a (backPath e a c)
      (T + (gap e a c + 1) + 1) ((e c : ℤ), 1)
    rw [show (goPath e a c).length = gap e a c + 1 by simp [goPath]] at h2
    rw [show (backPath e a c).length = gap e a c + 1 by simp [backPath]] at h3
    have h4 := (h2.append ((timed_cons (L := L) (k := k) (e := e) (c := T + τ - 1)
      (R := U.filter (off (off A a) c))
      (x := ((some 3, T + (gap e a c + 1), ((e c : ℤ), 1)), .cnot a c hac, some l, k)) rfl
        fun _ => show T + (gap e a c + 1) < T + τ - 1 by omega).append h3 (Nat.le_succ _)
          (Nat.le_add_right _ _))
      (Nat.le_add_right _ _) (by omega)).append
        (timed_idle (e := e) (U := U) k _ A (τ - (2 * gap e a c + 3)) _) (by omega)
          (Nat.le_add_right _ _)
    rwa [show T + (gap e a c + 1) + 1 + (gap e a c + 1) + (τ - (2 * gap e a c + 3)) = T + τ by
      omega] at h4

/-- **The times of the routed program**: its entries are in the order of their times, and the
entries of an operation act at least two time steps after every earlier operation. -/
theorem timed_route (hτ : ∀ a c, 2 * gap e a c + 3 ≤ τ) {rk : L → ℕ} :
    ∀ (P : List (L × CSSTower.Op Q)) (T : ℕ) (A : Q → Bool),
      (P.Pairwise fun x y => rk x.1 ≤ rk y.1) →
      (route e U τ rk T A P).Pairwise (fun x y => x.1.2.1 ≤ y.1.2.1) ∧
        (∀ x ∈ route e U τ rk T A P, T ≤ x.1.2.1) ∧
        ∀ x ∈ route e U τ rk T A P, ∀ y ∈ route e U τ rk T A P, x.2.2.1 ≠ none →
          x.2.2.2 < y.2.2.2 → x.1.2.1 + 2 ≤ y.1.2.1
  | [], _, _, _ => ⟨List.Pairwise.nil, by simp [route], by simp [route]⟩
  | (l, op) :: P, T, A, hs => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    obtain ⟨h3, h4⟩ := timed_rblk (U := U) hτ (rk l + 1) T A l op
    obtain ⟨h5, h6, h7⟩ := timed_route hτ P (T + τ) (regAfter A op) h2
    have h8 := fun x hx => ((ent_rblk (e := e) (U := U) (τ := τ) (rk l + 1) T A l op).1 x hx).1
    have h9 : ∀ x ∈ route e U τ rk (T + τ) (regAfter A op) P, rk l + 1 ≤ x.2.2.2 := by
      intro x hx
      obtain ⟨z, hz, h⟩ := (ent_route rk P _ _).1 x hx
      rw [h.1]
      exact Nat.succ_le_succ (h1 z hz)
    refine ⟨List.pairwise_append.mpr ⟨h3, h5, fun x hx y hy =>
      ((h4 x hx).2.1.trans_le (h6 y hy)).le⟩, fun x hx => ?_, fun x hx y hy hl hxy => ?_⟩
    · exact (List.mem_append.mp hx).elim (fun hx => (h4 x hx).1) fun hx =>
        (Nat.le_add_right _ _).trans (h6 x hx)
    · rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · rw [h8 x hx, h8 y hy] at hxy
        exact absurd hxy (lt_irrefl _)
      · have h10 := (h4 x hx).2.2 hl
        have h11 := h6 y hy
        omega
      · rw [h8 y hy] at hxy
        exact absurd hxy (Nat.not_lt.mpr (h9 x hx))
      · exact h7 x hx y hy hl hxy

end Times

section Routed

variable {Out : Type} {V : BS5Tower.UCirc Out}

/-- The entries of the routed circuit are in the order of their times. -/
theorem time_sorted_routeC : (routeX V).1.prog.Pairwise
    fun y z => ((routeX V).2 y.1).2.1 ≤ ((routeX V).2 z.1).2.1 := by
  have h1 := (timed_route (U := qbs V) (gap_le V) V.C.prog 1 (isIn V) V.causal.sorted).1
  have h2 : (ents V).Pairwise fun x y => x.1.2.1 ≤ y.1.2.1 := by
    refine List.pairwise_append.mpr ⟨?_, h1, fun x hx y _ => ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl)
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact Nat.zero_le _
  exact List.pairwise_map.mpr ((List.pairwise_lt_finRange (ents V).length).imp fun {i j} hij =>
    List.pairwise_iff_get.mp h2 i j hij)

/-- An entry of the routed circuit that carries out an operation belongs to the routed program. -/
theorem mem_route_of_mainL {i : (routeX V).1.L} {l : V.C.L} (h : mainL V i = some l) :
    (ents V).get i ∈ route (col V) (qbs V) (clock V) V.rk 1 (isIn V) V.C.prog := by
  refine (List.mem_append.mp (List.get_mem (ents V) i)).resolve_left fun h1 => ?_
  obtain ⟨q, -, h1⟩ := List.mem_map.mp h1
  rw [mainL, ← h1] at h
  exact absurd h (by simp)

/-- **The bases of the routed circuit depend only on outcomes that are at least two time steps
older.** -/
theorem routeB_time (κ κ' : (routeX V).1.L → Bool) (i : (routeX V).1.L)
    (h : ∀ i', ((routeX V).2 i').2.1 + 2 ≤ ((routeX V).2 i).2.1 → κ i' = κ' i') :
    routeB V κ i = routeB V κ' i := by
  unfold routeB
  cases hm : mainL V i with
  | none => rfl
  | some l =>
    refine V.causal.bas _ _ l fun j hj => ?_
    unfold readL
    refine decide_eq_decide.mpr (exists_congr fun i' => and_congr_right fun hi' => ?_)
    have h1 := (timed_route (U := qbs V) (gap_le V) V.C.prog 1 (isIn V) V.causal.sorted).2.2 _
      (mem_route_of_mainL hi') _ (mem_route_of_mainL hm) (by
        rw [show ((ents V).get i').2.2.1 = some j from hi']
        simp) (by
        rw [show ((ents V).get i').2.2.2 = _ from (ent_main hi').2.1,
          show ((ents V).get i).2.2.2 = _ from (ent_main hm).2.1]
        omega)
    rw [h i' h1]

/-- No basis is chosen for an arriving state. -/
theorem routeB_arr (κ : (routeX V).1.L → Bool) (i : (routeX V).1.L) (q : V.C.Q)
    (hi : (i, CSSTower.Op.prep q) ∈ (routeX V).1.prog)
    (ha : ((routeX V).2 i).1.isSome = true) : routeB V κ i = false := by
  have h1 : mainL V i = none := by rw [mainL, ArrAt.entry (V := V) ⟨hi, ha⟩]
  rw [routeB, h1]
  rfl

/-- A qubit that the program does not prepare arrives. -/
theorem exists_arrives {q : V.C.Q} (hq : ∀ y ∈ V.C.prog, y.2 ≠ .prep q) :
    ∃ i, (i, CSSTower.Op.prep q) ∈ (routeX V).1.prog ∧ ((routeX V).2 i).1.isSome = true := by
  have h1 : ((some 2, 0, home (col V) q), .prep q, none, 0) ∈ ents V :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨mem_qbs V q, by simpa [isIn] using hq⟩))
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h1
  refine ⟨i, List.mem_map.mpr ⟨i, List.mem_finRange i, by rw [hi]⟩, ?_⟩
  change ((ents V).get i).1.1.isSome = true
  rw [hi]
  rfl

/-- The routed circuit has at least as many locations as the circuit. -/
theorem length_le_routeC : V.C.prog.length ≤ (routeX V).1.prog.length := by
  have h1 := (ent_route (e := col V) (U := qbs V) (τ := clock V) V.rk V.C.prog 1 (isIn V)).2
  have h2 := List.length_filterMap_le carry
    (route (col V) (qbs V) (clock V) V.rk 1 (isIn V) V.C.prog)
  rw [h1] at h2
  refine h2.trans ?_
  change _ ≤ ((List.finRange (ents V).length).map _).length
  rw [List.length_map, List.length_finRange, ents, List.length_append]
  exact Nat.le_add_left _ _

end Routed

/-! ### The magic states of a circuit with slots -/

section Slots

variable {Out : Type}

/-- The magic states of the slots, one for every qubit of a slot. -/
noncomputable def slotM (F : FCirc Out) : F.Q → Option Bool :=
  Function.extend F.sq (fun s => some (F.kind s)) fun _ => none

theorem magSt_slotM (F : FCirc Out) : magSt (slotM F) = F.inVec F.w0 := by
  classical
  funext σ
  rw [slotM, magSt_extend F.sq_inj, FCirc.inVec]
  have h : ∀ s, magV (some (F.kind s)) (σ (F.sq s)) = F.w0 s (σ (F.sq s)) := fun s => by
    rw [FCirc.w0, BS5Fac.magZ]
    cases F.kind s <;> simp [magV, F2.sign_zero]
  simp only [h]

theorem slotM_arrives {F : FCirc Out} (hF : F.WF) (hP : PlainF F) (q : F.Q)
    (h : (slotM F q).isSome = true) : ∃ i, (i, CSSTower.Op.prep q) ∈ (routeX (F.toU hF)).1.prog ∧
      ((routeX (F.toU hF)).2 i).1.isSome = true := by
  by_cases hq : ∃ s, F.sq s = q
  · obtain ⟨s, rfl⟩ := hq
    exact exists_arrives (V := F.toU hF) fun y hy => hP.2.1 y hy s
  · rw [slotM, Function.extend_apply' _ _ _ hq] at h
    exact absurd h (by simp)

variable {F : FCirc Out} (hF : F.WF) (hP : PlainF F) (r : ℕ)

/-- The magic states of the circuit with `r` rounds of distillation. -/
noncomputable def roundsM : (routeX (roundsU hF r)).1.Q → Option Bool := slotM (FCirc.rounds r F)

include hP in
theorem roundsM_arrives (q : (routeX (roundsU hF r)).1.Q) (h : (roundsM hF r q).isSome = true) :
    ∃ i, (i, CSSTower.Op.prep q) ∈ (routeX (roundsU hF r)).1.prog ∧
      ((routeX (roundsU hF r)).2 i).1.isSome = true :=
  slotM_arrives (FCirc.WF.rounds r hF) (PlainF.rounds r hP) q h

theorem input_roundsU : (roundsU hF r).ρ =
    vecMulVec (magSt (roundsM hF r)) (star (magSt (roundsM hF r))) :=
  congrArg (fun v => vecMulVec v (star v)) (magSt_slotM (FCirc.rounds r F)).symm

theorem length_rounds_le : ∀ (r : ℕ) (F : FCirc Out),
    F.prog.length ≤ (FCirc.rounds r F).prog.length
  | 0, _ => le_rfl
  | r + 1, F => by
    refine le_trans ?_ (length_rounds_le r F.distill)
    change _ ≤ (F.blocks.flatMap F.blockProg ++ F.prog.map _).length
    rw [List.length_append, List.length_map]
    exact Nat.le_add_left _ _

variable [Fintype Out] [DecidableEq Out] (h2 : 2 ≤ F.prog.length) (k : ℕ)

include h2 in
/-- **Every level of the simulation of a circuit with magic slots is a noisy circuit on the square
grid in time steps** (Gottesman, Definition 10.1, Section 15.2.2), over the gate alphabet of the CSS
circuits with the preparations of `|Y⟩` and `|A⟩` and with measurement bases that are chosen on
outcomes of earlier time steps (`AGP.Grid.gl_onGridInTime`). -/
theorem roundsN_onGridInTime (tw : Bool) :
    ∃ (s : KSpec magicAlphabet Out)
      (e : (lev tw (routeX (roundsU hF r)) k).1.L ≃ Fin (s.n + 2)), s.OnGridInTime ∧
      (roundsN hF hP r tw k).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk) e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (roundsN hF hP r tw k).ideal :=
  have hpl := plain_roundsU hF hP r
  gl_onGridInTime (μ := roundsM hF r) (placed_routeC hpl tw) free_routeC
    (routeB_eq hpl) routeB_arr (roundsM_arrives hF hP r) (input_roundsU hF r)
    ((h2.trans (length_rounds_le r F)).trans (length_le_routeC (V := roundsU hF r))) k
    time_sorted_routeC routeB_time

include h2 in
/-- **Every level of the simulation on two lines of a circuit with magic slots is a noisy circuit on
two rows of the square grid in time steps** (Gottesman, Section 15.2.2; `AGP.Grid.gl_onLines`). -/
theorem roundsN_onLines :
    ∃ (s : KSpec magicAlphabet Out)
      (e : (lev true (routeX (roundsU hF r)) k).1.L ≃ Fin (s.n + 2))
      (site : s.B → ℕ × ℕ) (τ : Fin (s.n + 2) → ℕ),
      s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
      (∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
      (∀ i c c', c ≠ c' →
        Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))) ∧
      (∀ i c, (site (s.circ.prog.pos i c)).2 < 2) ∧
      (roundsN hF hP r true k).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk)
        e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (roundsN hF hP r true k).ideal :=
  have hpl := plain_roundsU hF hP r
  gl_onLines (μ := roundsM hF r) (placed_routeC hpl true) free_routeC
    (routeB_eq hpl) routeB_arr (roundsM_arrives hF hP r) (input_roundsU hF r)
    ((h2.trans (length_rounds_le r F)).trans (length_le_routeC (V := roundsU hF r))) k rfl
    time_sorted_routeC routeB_time

end Slots

/-! ### The families -/

section Families

open BS5Fac (adaptF exT)
open CRec (ALetter ILoc IsICircuit RK RA dilR)
open MagicRealize (RGate)

variable {ι R Out : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- The circuit with slots of an adaptive word on at least one qubit or record bit has at least two
locations: a preparation or a wait, and a measurement. -/
theorem two_le_length_adaptF [Nonempty (ι ⊕ R)] (l : List (ALetter ι R))
    (rd : (ι → F2) → (R → F2) → Out) : 2 ≤ (adaptF l rd).prog.length := by
  have h1 : (adaptF l rd).prog.length = Fintype.card (adaptF l rd).L := by
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup (adaptF l rd).nodup]
    exact congrArg Finset.card
      (Finset.eq_univ_of_forall fun l' => List.mem_toFinset.mpr ((adaptF l rd).complete l'))
  have h2 : 0 < Fintype.card (ι ⊕ R) := Fintype.card_pos
  have h3 : Fintype.card (adaptF l rd).L =
      Fintype.card (((ι ⊕ R) ⊕ Fin (exT l).length × Fin 3) ⊕
        (Fin (exT l).length × Fin 6 ⊕ (ι ⊕ R))) := rfl
  rw [h1, h3]
  simp only [Fintype.card_sum, Fintype.card_prod] at h2 ⊢
  omega

variable {tw : Bool}

/-- **Every level of the family of the circuits of `H`, `S`, `T`, `CNOT`, intermediate measurements
and feed-forward is a noisy circuit on the square grid in time steps** (Gottesman, Definitions 10.1
and 14.10, Section 15.2.2), for a circuit with at least one qubit or record bit. -/
theorem univFamily_onGridInTime (C : (univFamily tw).Circ) (hC : 0 < C.1 + C.2.1) (l : ℕ) :
    ∃ (s : KSpec magicAlphabet ((Fin C.1 → F2) × (Fin C.2.1 → F2)))
      (e : (univFamily tw).Loc C l ≃ Fin (s.n + 2)), s.OnGridInTime ∧
      ((univFamily tw).tower C l).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk)
        e.toEmbedding ∅ ∧
      s.circ.cm.ideal = ((univFamily tw).tower C l).ideal :=
  have : Nonempty (Fin C.1 ⊕ Fin C.2.1) := Fintype.card_pos_iff.mp (by simpa using hC)
  roundsN_onGridInTime _ (plainF_adaptF _ C.2.2.property) l (two_le_length_adaptF _ _) l tw

/-- **Every level of the family on two lines is a noisy circuit on two rows of the square grid in
time steps.** -/
theorem univFamily_onLines (C : (univFamily true).Circ) (hC : 0 < C.1 + C.2.1) (l : ℕ) :
    ∃ (s : KSpec magicAlphabet ((Fin C.1 → F2) × (Fin C.2.1 → F2)))
      (e : (univFamily true).Loc C l ≃ Fin (s.n + 2)) (site : s.B → ℕ × ℕ) (τ : Fin (s.n + 2) → ℕ),
      s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
      (∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
      (∀ i c c', c ≠ c' →
        Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))) ∧
      (∀ i c, (site (s.circ.prog.pos i c)).2 < 2) ∧
      ((univFamily true).tower C l).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk)
        e.toEmbedding ∅ ∧
      s.circ.cm.ideal = ((univFamily true).tower C l).ideal :=
  have : Nonempty (Fin C.1 ⊕ Fin C.2.1) := Fintype.card_pos_iff.mp (by simpa using hC)
  roundsN_onLines _ (plainF_adaptF _ C.2.2.property) l (two_le_length_adaptF _ _) l

section Instrument

variable {K : Type} [Fintype K] [DecidableEq K] {κ O A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)] [Nonempty ι] (m : K → ℕ) (c : List (List (ILoc κ O A ι R)))
  (hc : IsICircuit c) (ws : ∀ k, List (RGate (RK κ O m k ⊕ RA A k)))

theorem two_le_length_instrF : 2 ≤ (instrF m c hc ws).prog.length :=
  have i : ι := Classical.arbitrary ι
  have : Nonempty (CRec.CQ (RA A) (CRec.AQ O m ι ι) ⊕ CRec.RR m R (Fin (c.flatten.length + 1))) :=
    ⟨.inl (.inl (.inl i))⟩
  two_le_length_adaptF _ _

/-- **Every level of the simulation of a circuit of instruments is a noisy circuit on the square
grid in time steps** (Gottesman, Definition 10.1, Section 15.2.2). -/
theorem instrF_onGridInTime (l : ℕ) :
    ∃ (s : KSpec magicAlphabet (ι ⊕ R → F2))
      (e : (lev tw (routeX (roundsU (wf_instrF m c hc ws) l)) l).1.L ≃ Fin (s.n + 2)),
      s.OnGridInTime ∧
      (roundsN (wf_instrF m c hc ws) (plainF_instrF m c hc ws) l tw l).RealizedAlong
        (s.circ.cm.noisyViewAny s.circ.blk) e.toEmbedding ∅ ∧
      s.circ.cm.ideal =
        (roundsN (wf_instrF m c hc ws) (plainF_instrF m c hc ws) l tw l).ideal :=
  roundsN_onGridInTime _ _ l (two_le_length_instrF m c hc ws) l tw

/-- **Every level of the simulation on two lines of a circuit of instruments is a noisy circuit on
two rows of the square grid in time steps.** -/
theorem instrF_onLines (l : ℕ) :
    ∃ (s : KSpec magicAlphabet (ι ⊕ R → F2))
      (e : (lev true (routeX (roundsU (wf_instrF m c hc ws) l)) l).1.L ≃ Fin (s.n + 2))
      (site : s.B → ℕ × ℕ) (τ : Fin (s.n + 2) → ℕ),
      s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
      (∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
      (∀ i c c', c ≠ c' →
        Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))) ∧
      (∀ i c, (site (s.circ.prog.pos i c)).2 < 2) ∧
      (roundsN (wf_instrF m c hc ws) (plainF_instrF m c hc ws) l true l).RealizedAlong
        (s.circ.cm.noisyViewAny s.circ.blk) e.toEmbedding ∅ ∧
      s.circ.cm.ideal =
        (roundsN (wf_instrF m c hc ws) (plainF_instrF m c hc ws) l true l).ideal :=
  roundsN_onLines _ _ l (two_le_length_instrF m c hc ws) l

end Instrument

end Families

end Grid

end AGP
