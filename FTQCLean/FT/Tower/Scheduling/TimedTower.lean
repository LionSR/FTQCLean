/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.InjectedWaits
import FTQCLean.FT.Tower.Scheduling.LayeredWaits

/-!
# The Steane tower with an input, with its schedule and all its waits

This file adds a schedule and all waits to the Steane tower over a circuit with an input, outputs
and feed-forward (`STower.InjCircuit.tower`). At every level the qubits wait until their next
location, and these waits are locations with faults like all others.

## Main statements

* `STower.TInj`: such a circuit with a schedule. `STower.TInj.next`: one level of the tower, with
  its waits, and `STower.TInj.tower` all levels.
* `STower.TInj.Tight.tower`: the tower has no unlisted waits, if the circuit has none.
* `STower.TInj.Lag`: a gate that depends on earlier outcomes acts more than `δ` steps after the
  locations on whose outcomes it depends. `STower.TInj.Lag.tower`: this time grows by a factor of
  `270` with every level. `STower.TInj.Lag.gates`: the gates that the controller chooses depend only
  on outcomes that are that old. So the classical computer has time to decode.
* `STower.TInj.sim`: the tower simulates the circuit.
* `STower.TInj.mass_mal_le`, `STower.TInj.mass_wit_le`: the rates of the locations that fail, and of
  the errors on the outputs.
* `STower.TInj.card_tower_le`: the size.

## Restrictions

Pauli faults. The locations of one gadget act one after another. A qubit is counted from its first
to its last location. The number of steps of the classical computer is not analysed: `Lag` says how
many steps it has.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Chapters 10 and 13 and Theorem 14.6; *Fault-Tolerant Quantum Computation with
Constant Overhead*, `arXiv:1310.2984v3`, Section 5. The constants are not from the sources.
-/

open Finset

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags DecodingNoise

/-- **A circuit with an input, outputs and feed-forward, with a schedule.** No property of the
schedule is required here: see `TInj.Tight` and `TInj.Lag`. -/
structure TInj (R I : Type) {J : Type} (rJ : J → ℕ) where
  /-- The circuit. -/
  X : InjCircuit R I rJ
  /-- The time step of every location. -/
  tm : X.C.L → ℕ
  /-- The time step of the last locations on the outputs, if the circuit is tight. -/
  tE : ℕ
  /-- The input is not in the region of an output. -/
  inp : ∀ i r, X.wl r ∉ X.regs.reg i

namespace TInj

variable {R I J : Type} {rJ : J → ℕ}

/-- The number of waits added after a location: until the next location on the qubit, at most
`2 * blockTime`. -/
def gap (T : TInj R I rJ) : T.X.C.L → T.X.C.Q → ℕ := gapAt (2 * blockTime) T.tm T.X.C.prog

theorem gap_eq_zero (T : TInj R I rJ) (l : T.X.C.L) (q : T.X.C.Q)
    (hq : q ∉ (T.X.C.opAt l).supp) : T.gap l q = 0 :=
  gapAt_eq_zero T.X.C.nodup (T.X.C.opAt_mem l) hq

theorem gap_last (T : TInj R I rJ) (i : I) : T.gap (T.X.regs.last i) (T.X.o i) = 0 := by
  obtain ⟨A, B, h1, h2, -⟩ := T.X.regs.last_spec i
  have h3 := T.X.C.nodup
  rw [← h1] at h3
  exact (congrArg (fun P => gapAt (2 * blockTime) T.tm P (T.X.regs.last i) (T.X.o i)) h1).symm.trans
    (gapAt_last h3 h2)

/-- **The circuit with its waits listed.** -/
def pad (T : TInj R I rJ) : TInj R I rJ where
  X := T.X.pad T.gap T.gap_eq_zero T.gap_last
  tm := padTime T.tm
  tE := T.tE
  inp := T.inp

/-- **A circuit without unlisted waits**: on every qubit the locations, from the first to the last,
take consecutive time steps, and the last locations on the outputs take the same step. -/
structure Tight (T : TInj R I rJ) : Prop where
  gaps : Gaps 0 T.tm T.X.C.prog
  last : ∀ i, T.tm (T.X.regs.last i) = T.tE

/-- With its waits listed, a circuit with bounded gaps has no unlisted waits. -/
theorem tight_pad {T : TInj R I rJ} (h : Gaps (2 * blockTime) T.tm T.X.C.prog)
    (hl : ∀ i, T.tm (T.X.regs.last i) = T.tE) : T.pad.Tight where
  gaps := gaps_padP T.X.C.nodup (fun _ _ _ => rfl) h
  last := hl

/-- The gate at a location depends on the logical record. -/
def Dep (T : TInj R I rJ) (s : T.X.C.L) : Prop :=
  ∃ κ κ', ¬ (T.X.had κ s = T.X.had κ' s ∧ T.X.ph κ s = T.X.ph κ' s)

/-- **There is time for the classical computation**: a gate that depends on the record acts more
than `δ` steps after all locations of a smaller rank. By `InjCircuit.flags` and `InjCircuit.causal`
it depends only on the outcomes of these. -/
def Lag (δ : ℕ) (T : TInj R I rJ) : Prop :=
  ∀ s, T.Dep s → ∀ t, T.X.rk t < T.X.rk s → T.tm t + δ < T.tm s

/-- **The gates that the controller chooses depend only on old outcomes.** Let `κ` and `κ'` be the
logical records that the controller decodes from the records `r` and `r'`. If these agree at all
locations more than `δ` steps before `s`, the gate at `s` is the same. -/
theorem Lag.gates [Finite J] {δ : ℕ} {T : TInj R I rJ} (h : T.Lag δ) {s : T.X.C.L}
    {r r' : T.X.C.L → Bool} (hr : ∀ t, T.tm t + δ < T.tm s → r t = r' t) {κ κ' : J → Bool}
    (hκ : T.X.ro κ r = κ) (hκ' : T.X.ro κ' r' = κ') :
    T.X.had κ s = T.X.had κ' s ∧ T.X.ph κ s = T.X.ph κ' s := by
  by_contra hd
  have h1 := h s ⟨κ, κ', hd⟩
  have key : ∀ n j, rJ j < n → rJ j < T.X.rk s → κ j = κ' j := by
    intro n
    induction n with
    | zero => exact fun j hj => absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      intro j hj hs
      rw [← hκ, ← hκ']
      exact T.X.causal κ κ' r r' j (fun i hi => ih i (by omega) (by omega))
        fun t ht => hr t (h1 t (by omega))
  exact hd (T.X.flags κ κ' s fun j hj => key _ j (Nat.lt_succ_self _) hj)

variable [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]

/-- The schedule of one level: that of `STower.simTime`, after `18` steps in which the encoders of
the input act. -/
def coreTime (T : TInj R I rJ) : T.X.next.C.L → ℕ :=
  Sum.elim (fun x : R × Fin 18 => blockTime * T.tm (T.X.wl x.1) + x.2.val)
    fun s => simTime (I := I) T.X.fix.prog T.tm T.tE s + 18

/-- One level without its waits. -/
noncomputable def core (T : TInj R I rJ) : TInj R I rJ where
  X := T.X.next
  tm := T.coreTime
  tE := blockTime * (T.tE + 1) + 11 + 18
  inp _ _ := fun ⟨_, _, h⟩ => Sum.inr_ne_inl h

/-- **One level of the tower, with its waits.** -/
noncomputable def next (T : TInj R I rJ) : TInj R I rJ := T.core.pad

/-- **The tower with all its waits.** -/
noncomputable def tower (T : TInj R I rJ) : ℕ → TInj R I rJ
  | 0 => T
  | k + 1 => (T.tower k).next

/-! ### No unlisted waits -/

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
theorem times_shift {L Q : Type} [DecidableEq Q] (τ : L → ℕ) (c : ℕ) (P : List (L × Op Q)) (z : Q) :
    times (fun l => τ l + c) P z = (times τ P z).map (· + c) := by
  simp [times, Function.comp_def]

omit [DecidableEq R] in
/-- The locations of the encoder of the block `ι r` take the time steps `0, …, 17` of its window. -/
theorem times_epre {B : Type} [DecidableEq B] {ι : R → B} (hι : Function.Injective ι) (c : R → ℕ)
    [DecidableEq R] (z : B × Fin 7) :
    (times (fun x : R × Fin 18 => c x.1 + x.2.val) (epre ι).prog z).Pairwise (· < ·) ∧
      ∀ a ∈ times (fun x : R × Fin 18 => c x.1 + x.2.val) (epre ι).prog z, ∃ r, z.1 = ι r ∧
        c r ≤ a ∧ a < c r + 18 := by
  have hs : ∀ r, ∀ y ∈ eblock ι r, z ∈ y.2.supp → z.1 = ι r ∧ y.1.1 = r := fun r y hy hz => by
    obtain ⟨x, -, rfl⟩ := mem_eblock hy
    exact ⟨supp_mapOp7 _ _ hz, rfl⟩
  refine ⟨pairwise_times (List.pairwise_flatMap.2 ⟨fun r _ => ?_, (nodup_toList _).imp
    fun {r r'} hr y hy y' hy' h h' => absurd (hι ((hs r y hy h).1.symm.trans (hs r' y' hy' h').1))
      hr⟩), fun a ha => ?_⟩
  · rw [eblock, List.pairwise_map, List.pairwise_map]
    have h1 : encProg.Pairwise fun x y => x.1 < y.1 := by
      unfold encProg
      simp only [List.pairwise_cons]
      decide
    exact h1.imp fun h _ _ => Nat.add_lt_add_left h _
  · obtain ⟨y, hy, hz, rfl⟩ := mem_times ha
    obtain ⟨r, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨h1, h2⟩ := hs r y hy hz
    have := y.1.2.isLt
    exact ⟨r, h1, by rw [h2]; omega, by rw [h2]; omega⟩

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] in
/-- A location of the simulation on the block of the qubit `q` belongs to a location on `q`. -/
theorem supp_of_block {L Q : Type} [DecidableEq L] [DecidableEq Q] {P : List (L × Op Q)}
    {x : L × Op Q} {y : Site P × Op (FQ P)} (hy : y ∈ blockProg P x) {q : Q} {m : Fin 7}
    (hz : ((Sum.inl q, m) : FQ P) ∈ y.2.supp) : q ∈ x.2.supp := by
  rcases mem_blockProg hy with ⟨g, rfl⟩ | ⟨k, h, g, -, h2, rfl⟩
  · rcases CSSTower.supp_gadOp _ _ _ hz with ⟨q', hq, i, he⟩ | ⟨c, i, he⟩
    · exact Sum.inl_injective (congrArg Prod.fst he) ▸ hq
    · simp [gb] at he
  · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, he⟩ | ⟨c, i, he⟩
    · exact Sum.inl_injective (congrArg Prod.fst he) ▸ h2
    · simp [eb] at he

/-- **One level has gaps of at most `2 * blockTime` steps.** -/
theorem gaps_core {T : TInj R I rJ} (h : T.Tight) :
    Gaps (2 * blockTime) T.coreTime T.X.next.C.prog := by
  classical
  have hG : Gaps (2 * blockTime) (simTime T.X.fix.prog T.tm T.tE) (dprog T.X.fix.prog T.X.o) := by
    refine gaps_dprog T.X.fix.nodup T.X.oinj (fun z => ?_) (fun i t ht => ?_)
    · exact (times_fixP T.tm T.X.regT T.X.C.prog z).symm ▸ h.gaps z
    · have h0 : t ∈ (times T.tm T.X.C.prog (T.X.o i)).getLast? :=
        times_fixP T.tm T.X.regT T.X.C.prog (T.X.o i) ▸ ht
      obtain ⟨A, B, h1, h2, -⟩ := T.X.regs.last_spec i
      rw [← h1, times_append, times_cons, ite_eq_left
        (show T.X.o i ∈ (Op.wait (T.X.o i)).supp from List.mem_singleton_self _),
        times_eq_nil h2, List.getLast?_append] at h0
      have h3 : T.tm (T.X.regs.last i) = t := by simpa using h0
      exact h3.symm.trans (h.last i)
  intro z
  have e : times T.coreTime T.X.next.C.prog z =
      times (fun x : R × Fin 18 => blockTime * T.tm (T.X.wl x.1) + x.2.val)
        (epre fun r => dB T.X.fix (T.X.ι r)).prog z ++
      (times (simTime T.X.fix.prog T.tm T.tE) (dprog T.X.fix.prog T.X.o) z).map (· + 18) := by
    refine (times_append _ _ _ _).trans (congrArg₂ (· ++ ·) (times_map _ _ _ _)
      ((times_map _ _ _ _).trans (times_shift _ _ _ _)))
  obtain ⟨h1, h2⟩ := times_epre (dB_injective (C := T.X.fix) T.X.inj)
    (fun r => blockTime * T.tm (T.X.wl r)) z
  rw [e]
  refine List.isChain_append.2 ⟨(h1.imp_of_mem (S := fun a b => a < b ∧ b ≤ a + 2 * blockTime + 1)
    fun {a b} ha hb hab => ?_).isChain, (List.isChain_map _).2 ((hG z).imp fun a b h => by omega),
      fun a ha b hb => ?_⟩
  · refine ⟨hab, ?_⟩
    obtain ⟨r, h3, h4, h5⟩ := h2 a ha
    obtain ⟨r', h3', h4', h5'⟩ := h2 b hb
    obtain rfl := dB_injective (C := T.X.fix) T.X.inj (h3.symm.trans h3')
    simp only [blockTime] at *
    omega
  · obtain ⟨r, h3, h4, h5⟩ := h2 a (List.mem_of_getLast? ha)
    rw [Option.mem_def, List.head?_map, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨z, m⟩ := z
    obtain rfl : z = Sum.inl (T.X.ι r) := h3
    -- the locations on `ι r` start with the wait `wl r`
    have hq : ∀ x ∈ T.X.fix.prog, T.X.ι r ∈ x.2.supp → T.tm (T.X.wl r) ≤ T.tm x.1 :=
      fun x hx hxq => by
        have h6 : T.tm x.1 ∈ times T.tm T.X.C.prog (T.X.ι r) := by
          rw [← times_fixP T.tm T.X.regT]
          exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using hxq⟩, rfl⟩
        obtain ⟨A, B, h7, h8⟩ := T.X.first r
        have h9 := ((h.gaps (T.X.ι r)).imp (S := (· < ·)) fun _ _ h => h.1).pairwise
        rw [h7, times_append, times_eq_nil h8, List.nil_append, times_cons, ite_eq_left
          (show T.X.ι r ∈ (Op.wait (T.X.ι r)).supp from List.mem_singleton_self _)] at h6 h9
        rcases List.mem_cons.1 h6 with h6 | h6
        · exact h6.ge
        · exact ((List.pairwise_cons.1 h9).1 _ h6).le
    obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ T.X.fix.prog, x.1 = T.X.wl r ∧ T.X.ι r ∈ x.2.supp := by
      obtain ⟨A, B, h7, -⟩ := T.X.first r
      have h8 : (T.X.wl r, [T.X.ι r]) ∈ T.X.fix.prog.map fun x => (x.1, x.2.supp) := by
        refine (QLocal.map_supp_fixP T.X.regT T.X.C.prog).symm ▸ List.mem_map.2
          ⟨(T.X.wl r, .wait (T.X.ι r)), ?_, rfl⟩
        rw [h7]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨x, hx, hx'⟩ := List.mem_map.1 h8
      exact ⟨x, hx, congrArg Prod.fst hx', by
        rw [show x.2.supp = [T.X.ι r] from congrArg Prod.snd hx']; exact List.mem_singleton_self _⟩
    have h10 : blockTime * T.tm (T.X.wl r) ≤ b := by
      obtain ⟨y, hy, hyz, rfl⟩ := mem_times (List.mem_of_head? hb)
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
        obtain ⟨x', hx', hy⟩ := List.mem_flatMap.1 hy'
        exact (Nat.mul_le_mul_left _ (hq x' hx' (supp_of_block hy hyz))).trans
          (simTime_block T.X.fix.prog T.tm T.tE hy).1
      · obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, -, hy⟩ := List.mem_flatMap.1 hy'
        obtain ⟨y, -, rfl⟩ := mem_dblock hy
        have h11 := MInj.supp_mapOp7 _ _ hyz
        exact absurd (Sum.inl_injective h11).symm (T.X.sep i r)
    have h12 : b < blockTime * T.tm (T.X.wl r) + 90 := by
      obtain ⟨g, hg⟩ := exists_gadOp (Lk := Lnk T.X.fix.prog) x.1 x.2 hx2 m
      have h13 : simTime (I := I) T.X.fix.prog T.tm T.tE (Sum.inl (gs T.X.fix.prog x.1 g)) ∈
          times (simTime T.X.fix.prog T.tm T.tE) (dprog T.X.fix.prog T.X.o)
            (Sum.inl (T.X.ι r), m) :=
        List.mem_map.2 ⟨(Sum.inl (gs T.X.fix.prog x.1 g), gadOp x.1 x.2 g), List.mem_filter.2
          ⟨List.mem_append_left _ (List.mem_map.2 ⟨(gs T.X.fix.prog x.1 g, gadOp x.1 x.2 g),
            List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _
              (List.mem_map.2 ⟨g, mem_hLabels g, rfl⟩)⟩, rfl⟩), by simpa using hg⟩, rfl⟩
      have h14 := ((hG (Sum.inl (T.X.ι r), m)).imp (S := (· < ·)) fun _ _ h => h.1).pairwise
      have h15 := idxOf_hLabels_lt g
      rw [simTime_gs, hx1] at h13
      rcases hl : times (simTime T.X.fix.prog T.tm T.tE) (dprog T.X.fix.prog T.X.o)
        (Sum.inl (T.X.ι r), m) with _ | ⟨b', l⟩
      · rw [hl] at h13
        exact absurd h13 List.not_mem_nil
      · rw [hl] at h13 h14 hb
        obtain rfl : b' = b := by simpa using hb
        rcases List.mem_cons.1 h13 with h13 | h13
        · omega
        · have := (List.pairwise_cons.1 h14).1 _ h13
          omega
    simp only [blockTime] at *
    omega

/-- **One level keeps the property.** -/
theorem Tight.next {T : TInj R I rJ} (h : T.Tight) : T.next.Tight :=
  tight_pad (gaps_core h) fun _ => rfl

/-- **The tower over a circuit without unlisted waits has no unlisted waits.** -/
theorem Tight.tower {T : TInj R I rJ} (h : T.Tight) : ∀ k, (T.tower k).Tight
  | 0 => h
  | k + 1 => (h.tower k).next

/-! ### Time for the classical computation -/

/-- **One level multiplies the time for the classical computation** by `blockTime`, up to the waits
of the level. -/
theorem Lag.next {T : TInj R I rJ} {δ : ℕ} (h : T.Lag (δ + 2)) : T.next.Lag (blockTime * δ) := by
  have hc : ∀ s, T.core.Dep s → ∀ t, T.core.X.rk t < T.core.X.rk s →
      T.coreTime t + blockTime * (δ + 2) < T.coreTime s := by
    rintro (s | s | s) ⟨κ, κ', hd⟩ t ht
    · exact absurd ⟨rfl, rfl⟩ hd
    · have h1 : T.Dep (owner T.X.fix.prog s) := ⟨κ, κ', fun h1 =>
        hd ⟨ftHad_congr _ _ s h1.1, ftHad_congr _ _ s h1.2⟩⟩
      have h2 : ∀ l, T.X.rk l < T.X.rk (owner T.X.fix.prog s) →
          blockTime * T.tm l + blockTime * (δ + 2) + blockTime ≤
            blockTime * T.tm (owner T.X.fix.prog s) := fun l hl => by
        have h3 := Nat.mul_le_mul_left blockTime (Nat.succ_le_of_lt (h _ h1 l hl))
        rw [Nat.mul_succ, Nat.mul_add] at h3
        exact h3
      have hw : ∀ s : Site T.X.fix.prog, blockTime * T.tm (owner T.X.fix.prog s) ≤
          simTime (I := I) T.X.fix.prog T.tm T.tE (Sum.inl s) ∧
          simTime (I := I) T.X.fix.prog T.tm T.tE (Sum.inl s) <
            blockTime * T.tm (owner T.X.fix.prog s) + blockTime := by
        rintro (⟨k, h, g⟩ | ⟨l, g⟩)
        · have := idxOf_hLabels_lt g
          refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
          simp only [blockTime]
          split_ifs <;> omega
        · have := idxOf_hLabels_lt g
          refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
          simp only [blockTime]
          omega
      have h4 := hw s
      rcases t with t | t | t
      · have h5 := h2 _ ht
        have h6 := t.2.isLt
        change blockTime * T.tm (T.X.wl t.1) + t.2.val + blockTime * (δ + 2) <
          simTime (I := I) T.X.fix.prog T.tm T.tE (Sum.inl s) + 18
        simp only [blockTime] at *
        omega
      · have h5 := h2 _ ht
        have h6 := hw t
        change simTime (I := I) T.X.fix.prog T.tm T.tE (Sum.inl t) + 18 + blockTime * (δ + 2) <
          simTime (I := I) T.X.fix.prog T.tm T.tE (Sum.inl s) + 18
        simp only [blockTime] at *
        omega
      · exact absurd ht (not_lt.2 (T.X.le_top _))
    · exact absurd ⟨rfl, rfl⟩ hd
  rintro (s | s) ⟨κ, κ', hd⟩ t ht
  · have h1 := hc s ⟨κ, κ', hd⟩ (padBase (n := T.core.gap) t) ht
    have h2 : padTime (n := T.core.gap) T.coreTime t ≤
        T.coreTime (padBase (n := T.core.gap) t) + 2 * blockTime := by
      rcases t with t | ⟨⟨l, q⟩, i⟩
      · exact Nat.le_add_right _ _
      · have h3 : i.val < 2 * blockTime := i.isLt.trans_le (gapAt_le _ _ _ _ _)
        change T.coreTime l + 1 + i.val ≤ T.coreTime l + _
        omega
    change padTime (n := T.core.gap) T.coreTime t + _ < T.coreTime s
    replace h1 : T.coreTime (padBase (n := T.core.gap) t) + blockTime * (δ + 2) < T.coreTime s := h1
    rw [Nat.mul_add, mul_comm blockTime 2] at h1
    omega
  · exact absurd ⟨rfl, rfl⟩ hd

/-- **The time for the classical computation grows** by a factor of `blockTime = 270` with every
level: a gate that depends on outcomes acts more than `270 ^ k` steps after them. -/
theorem Lag.tower {T : TInj R I rJ} (h : T.Lag 4) : ∀ k, (T.tower k).Lag (blockTime ^ k + 3)
  | 0 => h
  | k + 1 => fun s hs t ht => by
    have h1 := (h.tower k).next (δ := blockTime ^ k + 1) s hs t ht
    rw [Nat.mul_add, ← pow_succ'] at h1
    change (T.tower k).next.tm t + _ < (T.tower k).next.tm s
    simp only [blockTime] at *
    omega

/-! ### The simulation and its rates -/

section Sim

variable [Fintype J]

/-- One level simulates the circuit. -/
noncomputable def step (T : TInj R I rJ) : InjCircuit.Sim T.X T.next.X :=
  (InjCircuit.Sim.next T.X T.inp).trans
    (InjCircuit.Sim.pad T.X.next T.core.inp T.core.gap T.core.gap_eq_zero T.core.gap_last)

/-- **The tower simulates the circuit.** -/
noncomputable def sim (T : TInj R I rJ) : ∀ k, InjCircuit.Sim T.X (T.tower k).X
  | 0 => .refl T.X T.inp
  | k + 1 => (T.sim k).trans (T.tower k).step

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype J] in
/-- **The faults that a location and its waits collect**: there are at most `1080` waits after a
location, at most `540` on each of its at most two qubits. -/
theorem sum_padMal_le (T : TInj R I rJ) {p : PadLab T.gap → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (l : T.X.C.L) (hc : ∀ s, padBase (n := T.gap) s = l → (∀ l', s ≠ Sum.inl l') → p s ≤ c) :
    familyWeight p (padMal T.gap l) ≤ p (Sum.inl l) + 1080 * c := by
  classical
  have h1 : familyWeight p (padMal T.gap l) = ∑ s with padBase (n := T.gap) s = l, p s :=
    (sum_image fun _ _ _ _ h => singleton_injective h).trans
      (sum_congr rfl fun s _ => prod_singleton _ _)
  let W : Finset (PadLab T.gap) := (T.X.C.opAt l).supp.toFinset.biUnion
    fun q => univ.image fun i => (Sum.inr ⟨(l, q), i⟩ : PadLab T.gap)
  have h2 : (univ.filter fun s : PadLab T.gap => padBase s = l) = insert (Sum.inl l) W := by
    ext s
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rcases s with l' | ⟨⟨l', q⟩, i⟩
      · obtain rfl : l' = l := (mem_filter.1 hs).2
        exact mem_insert_self _ _
      · obtain rfl : l' = l := (mem_filter.1 hs).2
        refine mem_insert_of_mem (mem_biUnion.2 ⟨q, ?_, mem_image_of_mem _ (mem_univ i)⟩)
        by_contra h
        exact (Nat.pos_iff_ne_zero.1 i.pos) (T.gap_eq_zero _ q fun h' => h (List.mem_toFinset.2 h'))
    · rcases mem_insert.1 hs with rfl | hs
      · exact mem_filter.2 ⟨mem_univ _, rfl⟩
      · obtain ⟨q, -, hs⟩ := mem_biUnion.1 hs
        obtain ⟨i, -, rfl⟩ := mem_image.1 hs
        exact mem_filter.2 ⟨mem_univ _, rfl⟩
  have h3 : Sum.inl l ∉ W := fun h => by
    obtain ⟨q, -, hs⟩ := mem_biUnion.1 h
    obtain ⟨i, -, h⟩ := mem_image.1 hs
    exact Sum.inr_ne_inl h
  have h4 : #W ≤ 1080 := by
    refine (card_biUnion_le_card_mul _ _ (2 * blockTime) fun q _ => ?_).trans
      ((Nat.mul_le_mul_right _ (?_ : _ ≤ 2)).trans (by norm_num [blockTime]))
    · exact card_image_le.trans ((card_fin _).le.trans (gapAt_le _ _ _ _ _))
    · refine (List.toFinset_card_le _).trans ?_
      cases T.X.C.opAt l <;> simp [Op.supp]
  rw [h1, h2, sum_insert h3]
  refine add_le_add le_rfl ((sum_le_card_nsmul _ _ c fun s hs => hc s ?_ ?_).trans ?_)
  · have h5 : s ∈ univ.filter fun s : PadLab T.gap => padBase s = l := h2 ▸ mem_insert_of_mem hs
    exact (mem_filter.1 h5).2
  · rintro l' rfl
    obtain ⟨q, -, hs⟩ := mem_biUnion.1 hs
    obtain ⟨i, -, h⟩ := mem_image.1 hs
    exact Sum.inr_ne_inl h
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) hc0

/-- **The rates after one level**, for the rate `c` of the locations and `ω` of the input:
`327645 (1081 c)²`, and `327645 (1081 c)² + 19457 c + ω` at the input. -/
theorem mass_step_le (T : TInj R I rJ) {p : T.next.X.C.L → ℝ} {c ω : ℝ} (h0 : ∀ l, 0 ≤ p l)
    (hc0 : 0 ≤ c) (hc : ∀ l, (∀ r, l ≠ T.next.X.wl r) → p l ≤ c)
    (hω : ∀ r, p (T.next.X.wl r) ≤ ω) :
    (∀ l, (∀ r, l ≠ T.X.wl r) → familyWeight p (T.step.mal l) ≤ 327645 * (1081 * c) ^ 2) ∧
      ∀ r, familyWeight p (T.step.mal (T.X.wl r)) ≤ 327645 * (1081 * c) ^ 2 + 19457 * c + ω := by
  have h1 : ∀ l, familyWeight p (T.step.mal l) ≤
      familyWeight (fun s => familyWeight p (padMal T.core.gap s)) (T.X.mal l) := fun l =>
    (familyWeight_biUnion_le h0 _ _).trans (sum_le_sum fun M _ => familyWeight_graft_le h0 _ M)
  have h2 : ∀ s, familyWeight p (padMal T.core.gap s) ≤ p (Sum.inl s) + 1080 * c := fun s =>
    T.core.sum_padMal_le hc0 s fun t _ ht => hc t fun r => ht _
  have h3 := T.X.mass_mal_le (p := fun s => familyWeight p (padMal T.core.gap s)) (c := 1081 * c)
    (ω := ω + 1080 * c) (fun s => familyWeight_nonneg h0 _) (fun s hs => (h2 s).trans (by
      have := hc (Sum.inl s) fun r h => hs r (Sum.inl_injective h)
      linarith)) fun r => (h2 _).trans (add_le_add (hω r) le_rfl)
  exact ⟨fun l hl => (h1 l).trans (h3.1 l hl), fun r => (h1 _).trans ((h3.2 r).trans (by linarith))⟩

/-- **The threshold of the tower with all its waits**, `1 / (327645 · 1081²)`. -/
noncomputable def waitThreshold : ℝ := 1 / (327645 * 1081 ^ 2)

theorem waitThreshold_pos : 0 < waitThreshold := by
  unfold waitThreshold
  norm_num

/-- **The rates after `k` levels**, for the rate `c` of the locations and `ω` of the input. -/
theorem mass_mal_le (T : TInj R I rJ) (k : ℕ) :
    ∀ {p : (T.tower k).X.C.L → ℝ} {c ω : ℝ}, (∀ l, 0 ≤ p l) → 0 ≤ c → c ≤ waitThreshold / 2 →
      (∀ l, (∀ r, l ≠ (T.tower k).X.wl r) → p l ≤ c) → (∀ r, p ((T.tower k).X.wl r) ≤ ω) →
      (∀ l, (∀ r, l ≠ T.X.wl r) → familyWeight p ((T.sim k).mal l) ≤
        waitThreshold * (c / waitThreshold) ^ 2 ^ k) ∧
      ∀ r, familyWeight p ((T.sim k).mal (T.X.wl r)) ≤ ω + 38915 * c := by
  have hT := waitThreshold_pos
  induction k with
  | zero =>
    intro p c ω h0 hc0 _ hc hω
    have h1 : ∀ l, familyWeight p ((T.sim 0).mal l) = p l := fun l =>
      (sum_singleton _ _).trans (prod_singleton _ _)
    refine ⟨fun l hl => ?_, fun r => ?_⟩
    · rw [h1, pow_zero, pow_one, mul_div_cancel₀ _ hT.ne']
      exact hc l hl
    · rw [h1]
      exact (hω r).trans (le_add_of_nonneg_right (by positivity))
  | succ k ih =>
    intro p c ω h0 hc0 hc1 hc hω
    have e : 327645 * (1081 * c) ^ 2 = waitThreshold * (c / waitThreshold) ^ 2 := by
      unfold waitThreshold
      ring
    have h1 := (T.tower k).mass_step_le h0 hc0 hc hω
    have h2 : 327645 * (1081 * c) ^ 2 ≤ c / 2 := by
      have h3 : c * c ≤ c * (waitThreshold / 2) := mul_le_mul_of_nonneg_left hc1 hc0
      unfold waitThreshold at h3
      nlinarith
    obtain ⟨h3, h4⟩ := ih (p := fun s => familyWeight p ((T.tower k).step.mal s))
      (c := 327645 * (1081 * c) ^ 2) (ω := 327645 * (1081 * c) ^ 2 + 19457 * c + ω)
      (fun s => familyWeight_nonneg h0 _) (by positivity) (by linarith) h1.1 h1.2
    have h5 : ∀ l, familyWeight p ((T.sim (k + 1)).mal l) ≤
        familyWeight (fun s => familyWeight p ((T.tower k).step.mal s)) ((T.sim k).mal l) :=
            fun l =>
      (familyWeight_biUnion_le h0 _ _).trans (sum_le_sum fun M _ => familyWeight_graft_le h0 _ M)
    refine ⟨fun l hl => (h5 l).trans ((h3 l hl).trans (le_of_eq ?_)), fun r => (h5 _).trans
      ((h4 r).trans (by linarith))⟩
    rw [e, mul_div_cancel_left₀ _ hT.ne', ← pow_mul, pow_succ' 2 k]

/-- The faults next to an output, for one level. -/
theorem mass_step_wit_le (T : TInj R I rJ) (i : I) {p : ℝ} (hp : 0 ≤ p) :
    familyWeight (fun _ => p) (T.step.wit i) ≤ 888582 * p := by
  have h1 : T.step.wit i = ∅ ∪ ((T.X.near i).image fun l => {l}).biUnion
      (graft (padMal T.core.gap)) := rfl
  rw [h1, empty_union]
  refine (familyWeight_graft_const hp (y := 1081 * p) (fun s => ?_) _).trans ?_
  · exact (T.core.sum_padMal_le (p := fun _ => p) hp s fun _ _ _ => le_rfl).trans (by linarith)
  · refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity).trans ?_
    refine (sum_congr rfl fun s _ => prod_singleton _ _).trans_le ?_
    rw [sum_const, nsmul_eq_mul]
    have h2 : (#(T.X.near i) : ℝ) ≤ 822 := by exact_mod_cast T.X.card_near_le i
    nlinarith [mul_le_mul_of_nonneg_right h2 hp]

/-- **The errors on an output have a rate linear in `p`**, for any number of levels. -/
theorem mass_wit_le (T : TInj R I rJ) (i : I) (k : ℕ) : ∀ {p : ℝ}, 0 ≤ p →
    p ≤ waitThreshold / 2 → familyWeight (fun _ => p) ((T.sim k).wit i) ≤ 1777164 * p := by
  induction k with
  | zero => exact fun hp _ => sum_empty.trans_le (by positivity)
  | succ k ih =>
    intro p hp hp1
    have h2 : 327645 * (1081 * p) ^ 2 ≤ p / 2 := by
      have h3 : p * p ≤ p * (waitThreshold / 2) := mul_le_mul_of_nonneg_left hp1 hp
      unfold waitThreshold at h3
      nlinarith
    have h1 := ((T.tower k).mass_step_le (p := fun _ => p) (ω := p) (fun _ => hp) hp
      (fun _ _ => le_rfl) fun _ => le_rfl).1
    have h3 : familyWeight (fun _ => p) (((T.sim k).wit i).biUnion (graft (T.tower k).step.mal)) ≤
        familyWeight (fun _ => 327645 * (1081 * p) ^ 2) ((T.sim k).wit i) :=
      (familyWeight_biUnion_le (fun _ => hp) _ _).trans (sum_le_sum fun M hM =>
        (familyWeight_graft_le (fun _ => hp) _ M).trans (prod_le_prod₀
          (fun _ _ => familyWeight_nonneg (fun _ => hp) _) fun s hs => h1 s fun r h =>
            (T.sim k).inp i r (h ▸ (T.sim k).wit_reg i M hM s hs)))
    refine (familyWeight_union_le (fun _ => hp) _ _).trans ((add_le_add ((T.tower
        k).mass_step_wit_le i hp)
      (h3.trans (ih (by positivity) (by linarith)))).trans ?_)
    linarith

omit [Fintype J] in
/-- **The size of the tower**: every level multiplies it by at most `462 · 1081`. The input counts
as `|R|` locations. -/
theorem card_tower_le (T : TInj R I rJ) : ∀ k, Fintype.card (T.tower k).X.C.L + Fintype.card R ≤
    499422 ^ k * (Fintype.card T.X.C.L + Fintype.card R)
  | 0 => (one_mul _).ge
  | k + 1 => by
    classical
    have ih := card_tower_le T k
    set T' := T.tower k
    have h1 : Fintype.card T'.core.X.C.L + Fintype.card R ≤
        462 * (Fintype.card T'.X.C.L + Fintype.card R) := T'.X.card_tower_le 1
    have h2 : Fintype.card (PadLab T'.core.gap) ≤ 1081 * Fintype.card T'.core.X.C.L := by
      rw [← card_univ, ← card_univ (α := T'.core.X.C.L)]
      refine card_le_mul_card_image_of_maps_to (f := padBase (n := T'.core.gap))
        (fun _ _ => mem_univ _) _ fun l _ => ?_
      have h3 := T'.core.sum_padMal_le (p := fun _ => 1) (c := 1) zero_le_one l
        fun _ _ _ => le_rfl
      have h4 : familyWeight (fun _ => (1 : ℝ)) (padMal T'.core.gap l) =
          #(univ.filter fun s : PadLab T'.core.gap => padBase s = l) := by
        unfold familyWeight
        simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one]
        rw [padMal, card_image_of_injective _ singleton_injective]
      rw [h4] at h3
      exact_mod_cast h3.trans (by norm_num : (1 : ℝ) + 1080 * 1 ≤ (1081 : ℕ))
    calc Fintype.card (PadLab T'.core.gap) + Fintype.card R
        ≤ 1081 * (Fintype.card T'.core.X.C.L + Fintype.card R) := by omega
      _ ≤ 1081 * (462 * (Fintype.card T'.X.C.L + Fintype.card R)) := Nat.mul_le_mul_left _ h1
      _ ≤ 1081 * (462 * (499422 ^ k * (Fintype.card T.X.C.L + Fintype.card R))) := by gcongr
      _ = _ := by ring

end Sim

end TInj

end STower
